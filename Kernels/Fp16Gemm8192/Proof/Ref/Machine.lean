-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Order.CausalThreadCount
public import Lemmas.V5.Frame
public import Lemmas.V5.NotEvent
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5

public section

/-! ## LoaderEvents -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
abbrev waitPred : Fin 8 → Nat := rWaitPred
abbrev waitBase : Fin 8 → Nat := rWaitAddr
abbrev waitPar : Fin 8 → Nat := rWaitPar

theorem code_wait_ops : ∀ b : Fin 8, kernel.code[(Site.wait b).pc]? =
    some ⟨none, .mbarWait (waitPred b) (waitBase b) 0 (.reg (waitPar b)) true .cta⟩
  | 0 => Cert.Shard1.code_mbarWait_0 | 1 => Cert.Shard1.code_mbarWait_1
  | 2 => Cert.Shard1.code_mbarWait_2 | 3 => Cert.Shard1.code_mbarWait_3
  | 4 => Cert.Shard1.code_mbarWait_4 | 5 => Cert.Shard1.code_mbarWait_5
  | 6 => Cert.Shard1.code_mbarWait_6 | 7 => Cert.Shard1.code_mbarWait_7

/-- The poll at block `b` names slot `b % 4`'s empty barrier in the loader's CTA and the
block's parity. -/
theorem wait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (b : Fin 8)
    (hs : d.site = .wait b) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
      (InputRing.producerParity b) ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := wait_event_step hpre b hs h hc hf
  exact ⟨ok, true, sc, he⟩

abbrev arriveBase (b : Fin 8) : Nat := rFullPtr (InputRing.slotOf b)
abbrev arriveTx : Fin 8 → Nat := rArriveTx

theorem code_arrive_ops : ∀ b : Fin 8, kernel.code[(Site.arrive b).pc]? =
    some ⟨none, .mbarArrive (arriveBase b) 0 (.reg (arriveTx b)) (.imm 1) true true .cta⟩
  | 0 => Cert.Shard1.code_mbarArrive_0 | 1 => Cert.Shard1.code_mbarArrive_1
  | 2 => Cert.Shard1.code_mbarArrive_2 | 3 => Cert.Shard1.code_mbarArrive_3
  | 4 => Cert.Shard1.code_mbarArrive_4 | 5 => Cert.Shard1.code_mbarArrive_5
  | 6 => Cert.Shard1.code_mbarArrive_6 | 7 => Cert.Shard1.code_mbarArrive_7

/-- The arrival at block `b` names slot `b % 4`'s full barrier in the cluster's leader CTA,
expecting 98304 bytes, with arrival count 1. -/
theorem arrive_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ rel sc, e = ⟨d.site.pc, .arrive (InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b))
      98304 1 rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := arrive_event_step hpre hg b hs h hc hf
  exact ⟨true, sc, he⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader

/-! ## LoaderDiscipline -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
private theorem waitClass_ne {op : Op}
    (hop : ∀ p b off par a sc, op ≠ .mbarWait p b off par a sc) :
    opEventClass op ≠ .wait := by
  intro h
  cases op <;> simp [opEventClass] at h
  case mem a => cases hk : a.kind <;> simp [hk] at h
  case warp w =>
    cases hk : w.kind <;> simp [hk] at h
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at h
  case mbarWait => exact hop _ _ _ _ _ _ rfl

theorem notWait_of_op {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState}
    (hop : ∀ p b off par a sc, op ≠ .mbarWait p b off par a sc)
    (hf : Fires pc (eventTmpl A L g t op) e o) :
    ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc := by
  intro l p ok acq sc hk
  have h := fires_eventClass hf
  have hn := waitClass_ne hop
  rw [hk] at h
  cases hc : opEventClass op <;> simp [hc, EventInClass] at h hn

theorem okPoll_of_notPoll {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {op : Op} {e : Event} {o : Option TState} {m : Loc}
    (hop : ∀ p b off par a sc, op ≠ .mbarWait p b off par a sc)
    (hf : Fires pc (eventTmpl A L g t op) e o) : okPoll m e = false :=
  okPoll_of_notWaitClass (waitClass_ne hop) hf

namespace Loader
abbrev drainBase : Fin 4 → Nat := rDrainAddr

theorem code_drain_ops : ∀ i : Fin 4, kernel.code[(Site.drain i).pc]? =
    some ⟨none, .mbarWait (rDrainPred i) (drainBase i) 0 (.reg rDrainPar) true .cta⟩
  | 0 => Cert.Shard1.code_mbarWait_9 | 1 => Cert.Shard1.code_mbarWait_10
  | 2 => Cert.Shard1.code_mbarWait_11 | 3 => Cert.Shard1.code_mbarWait_12

/-- The drain's poll of slot `i` names slot `i`'s empty barrier in the loader's CTA with
parity 1. -/
theorem drain_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (i : Fin 4)
    (hs : d.site = .drain i) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (InputRing.emptyLoc L (g / L.block) i) 1 ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := drain_event_step hpre i hs h hc hf
  exact ⟨ok, true, sc, he⟩

/-- The task's CLC poll names the CTA's CLC barrier. -/
theorem clcWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok acq sc, p % 2 = d.cp % 2 ∧
      e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ := by
  obtain ⟨s, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_mbarWait_8)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hb : t.regs rClcWaitAddr = some (PTX.V5.Core.b32 (L.sharedBase + 104)) := h.2.2.2.2.2.2
  have hp : t.regs rCp = some (PTX.V5.Core.b32 cp) := h.2.2.2.2.1.2.2.2.2
  have hm := mbarLoc_b32 (L := L) (g := g) hb (by omega) (by omega)
  have hq : readBits L g t 32 (.reg rCp) = .ok (truncBits 32 (BitVec.ofNat 64 cp)) := by
    simp [readBits, readReg, hp, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨ok, acq, sc, he, -⟩ := fires_wait_at hm hq hf
  refine ⟨_, ok, acq, sc, ?_, he⟩
  rw [Nat.mod_mod, truncBits_parity]

private def isMbarWaitOp : Op → Bool
  | .mbarWait _ _ _ _ _ _ => true
  | _ => false

private theorem loader_notPoll_all : ∀ s : Site,
    s.polls = false →
      (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !isMbarWaitOp ins.op) = true := by
  decide +kernel

/-- The instruction at every other site is not a poll. -/
theorem code_notPoll (s : Site) (hs : s.polls = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) :
    ∀ p b off par a sc, ins.op ≠ .mbarWait p b off par a sc := by
  intro p b off par a sc hop
  have h := loader_notPoll_all s hs
  change kernel.code[Ref.refPcs.loaderPc s]? = some ins at hc
  simp [hc, hop, isMbarWaitOp] at h

theorem emptyLoc_eq {L : Launch} {c : Nat} {s s' : Fin 4} :
    InputRing.emptyLoc L c s = InputRing.emptyLoc L c s' ↔ s = s' := by
  constructor
  · intro h
    have := congrArg Loc.addr h
    simp only [InputRing.emptyLoc] at this
    exact Fin.ext (by omega)
  · rintro rfl; rfl

theorem okPoll_wait_empty {L : Launch} {g : Nat} {e : Event} {pc p : Nat} {ok acq : Bool}
    {sc : MbarScope} {s s' : Fin 4} (he : e = ⟨pc, .wait (emptyOf L g s') p ok acq sc⟩) :
    okPoll (emptyOf L g s) e = (ok && decide (s' = s)) := by
  rw [okPoll_wait he]
  simp only [emptyOf, emptyLoc_eq]
end Loader

theorem Prologue.next_loader {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {l : Loader.D}
    (hn : Prologue.next L g p e = some (some (.inr (.loader l)))) :
    l = Prologue.loaderStart L g ∨ l = Prologue.loaderIdle := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.loader.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## LoaderArrivals -/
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

/-! ## LoaderIssues -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- Whether an instruction issues a tensor load. -/
@[expose]
def tensorOp (op : Op) : Bool :=
  decide (opEventClass op = .tensorIssue)

theorem notTensor_of_tensorOp {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState} (hop : tensorOp op = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) : ∀ a sp, e.kind ≠ .tensorIssue a sp := by
  intro a sp hk
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [tensorOp, hcls, EventInClass] at hc hop

theorem issuesTo_notTensor {m : Loc} {e : Event}
    (h : ∀ a sp, e.kind ≠ .tensorIssue a sp) : issuesTo m e = false := by
  unfold issuesTo
  split
  · rename_i hk
    exact (h _ _ hk).elim
  · rfl

theorem fires_none_notTensor {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    ∀ a sp, e.kind ≠ .tensorIssue a sp := by
  intro a sp hk
  rcases fires_none_ends hf with ⟨f, h⟩ | h <;> rw [hk] at h <;> cases h

theorem issues_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (issuesTo m) = es.countP (issuesTo m) +
      if issuesTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

private theorem tensorLoadCopy_box {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec} (h : tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s)) :
    sharedEffAddr L g t ca dst off = .ok s.sharedBase ∧ s.clusterAddress = ca ∧
      s.group = (if grp then .two else .one) := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases hm : tensorMap L g t map cs lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  rcases hd : sharedEffAddr L g t ca dst off with f | dl <;> simp only [hd] at h
  · cases h
  repeat' (split at h <;> (try (cases h; done)))
  all_goals (cases h; refine ⟨rfl, rfl, ?_⟩; try simp_all)

theorem fires_cpTensor_box {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u)) :
    ∃ a s, e = ⟨pc, .tensorIssue a s⟩ ∧ tensorMapAddress L g t map = .ok a ∧
      (∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = lm.transfer d) ∧
      (s.rows = none ↔ lm = .tile) ∧
      sharedEffAddr L g t true dst off = .ok s.sharedBase ∧ s.clusterAddress = true ∧
      s.group = (if grp then .two else .one) := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := grp)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) with
    ⟨f, ht⟩ | ⟨a, s, ht⟩
  · rw [ht] at hf'
    cases hf'.2
  · rw [ht] at hf'
    obtain ⟨rfl, -⟩ := hf'
    have hcopy := (tensorTmpl_unicast_issue ht).1
    obtain ⟨hma, -, d, hd, -, hdesc, hrows⟩ := tensorLoadCopy_ok hcopy
    exact ⟨a, s, rfl, hma, ⟨d, hd, hdesc⟩, hrows, tensorLoadCopy_box hcopy⟩

namespace Loader
/-- The loads of block `b` are the tensor copies of the code at `(Site.load b j).pc`; each
completes on the mbarrier named by block `b`'s register. -/
theorem code_load_op : ∀ (b : Fin 8) (j : Fin 3), ∃ dst map cs,
    kernel.code[(Site.load b j).pc]? =
      some ⟨none, .cpTensor true true dst 0 map cs (arriveBase b) 0 none .tile⟩
  | 0, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_0⟩
  | 0, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_1⟩
  | 0, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_2⟩
  | 1, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_3⟩
  | 1, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_4⟩
  | 1, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_5⟩
  | 2, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_6⟩
  | 2, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_7⟩
  | 2, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_8⟩
  | 3, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_9⟩
  | 3, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_10⟩
  | 3, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_11⟩
  | 4, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_12⟩
  | 4, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_13⟩
  | 4, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_14⟩
  | 5, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_15⟩
  | 5, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_16⟩
  | 5, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_17⟩
  | 6, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_18⟩
  | 6, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_19⟩
  | 6, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_20⟩
  | 7, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_21⟩
  | 7, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_22⟩
  | 7, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_23⟩

/-- The load at block `b`, part `j`, is a tensor issue whose completion barrier is slot
`b % 4`'s full barrier in the cluster's leader CTA. -/
theorem load_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (b : Fin 8) (j : Fin 3)
    (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ addr spec, e = ⟨d.site.pc, .tensorIssue addr spec⟩ ∧
      spec.mbar = InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b) := by
  obtain ⟨s, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain ⟨dst, map, cs, hc'⟩ := code_load_op b j
  rw [hc'] at hc
  cases hc
  change Fires _ (tensorTmpl L g t (.cpTensor true true dst 0 map cs
    (arriveBase b) 0 none .tile)) e (some u) at hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := true)
    (dst := dst) (off := 0) (map := map) (cs := cs) (mb := arriveBase b) (moff := 0)
    (lm := .tile) with ⟨f, ht⟩ | ⟨addr, spec, ht⟩
  · rw [ht] at hf
    cases hf.2
  rw [ht] at hf
  obtain ⟨rfl, -⟩ := hf
  have hm := (tensorLoadCopy_ok (tensorTmpl_unicast_issue ht).1).2.1
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb : t.regs (arriveBase b) = some (fullPtr L g (b.val % 4)) := by
    have hfp := h.2.2.2.2.1.1.2.2.2.1
    have hready := h.2.2.2.2.2.2.2.2.2.2.1
    change t.regs (rFullPtr (InputRing.slotOf b)) = some (fullPtr L g (b.val % 4))
    have hslot : (InputRing.slotOf b).val = b.val % 4 := rfl
    rcases (show b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3 by omega) with
      h0 | h1 | h2 | h3
    · have : InputRing.slotOf b = 0 := Fin.ext (by omega)
      rw [this, h0]; exact hfp
    · have : InputRing.slotOf b = 1 := Fin.ext (by omega)
      rw [this, h1]; exact hready.1 (by omega)
    · have : InputRing.slotOf b = 2 := Fin.ext (by omega)
      rw [this, h2]; exact hready.2.1 (by omega)
    · have : InputRing.slotOf b = 3 := Fin.ext (by omega)
      rw [this, h3]; exact hready.2.2 (by omega)
  have hmb := mbarClusterLoc_ptr hb hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  refine ⟨addr, spec, rfl, ?_⟩
  exact Except.ok.inj (hm.symm.trans hmb)

private theorem loader_notTensor_all : ∀ s : Site,
    s.isLoad = false →
      (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !tensorOp ins.op) = true := by
  decide +kernel

/-- A loader site that is not a load runs an instruction that is not a tensor copy. -/
theorem code_tensorOp (s : Site) (hs : s.isLoad = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : tensorOp ins.op = false := by
  have h := loader_notTensor_all s hs
  change kernel.code[Ref.refPcs.loaderPc s]? = some ins at hc
  simpa [hc] using h

/-- A loader event fired at a site that is not a load is not a tensor issue. -/
theorem issuesTo_nonLoad {L : Launch} {g : Nat} {t : TState} {s : Site} {m : Loc} {e : Event}
    {ins : Instr} {o : Option TState} (hs : s.isLoad = false)
    (hc : kernel.code[s.pc]? = some ins) (hfire : Fires s.pc (eventTmpl Prod L g t ins.op) e o) :
    issuesTo m e = false :=
  issuesTo_notTensor (notTensor_of_tensorOp (code_tensorOp s hs hc) hfire)

/-- A tensor issue on slot `s`'s full barrier comes from a load of slot `s` that the loader still
has to issue. -/
theorem issue_pending {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {l : D} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hat : AtD L g l t) (hc : kernel.code[l.site.pc]? = some ins)
    (hfire : Fires l.site.pc (eventTmpl Prod L g t ins.op) e o) {s : Fin 4}
    (hk : issuesTo (fullOf L g s) e = true) : 1 ≤ remaining l s := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := l
  by_cases hl : site.isLoad = false
  · rw [issuesTo_nonLoad hl hc hfire] at hk
    cases hk
  · have hl' : site.isLoad = true := by simpa using hl
    obtain ⟨b, j, rfl⟩ : ∃ b j, site = .load b j := by
      cases site <;> first | exact ⟨_, _, rfl⟩ | simp [Site.isLoad] at hl'
    cases o with
    | none =>
      rw [issuesTo_notTensor (fires_none_notTensor hfire)] at hk
      cases hk
    | some u =>
      obtain ⟨addr, spec, rfl, hmb⟩ := load_event hpre hg b j rfl hat hc hfire
      simp only [issuesTo_tensorIssue, hmb, fullOf, fullLoc_eq_iff, decide_eq_true_eq] at hk
      have hj := j.isLt
      simp only [remaining, hk]
      simp only [↓reduceIte]
      omega
end Loader

namespace Prologue
private theorem prologue_notTensor_all : ∀ s : Site,
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !tensorOp ins.op) = true := by
  decide +kernel

/-- No prologue instruction is a tensor copy. -/
theorem code_tensorOp (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    tensorOp ins.op = false := by
  have h := prologue_notTensor_all s
  change kernel.code[Ref.refPcs.proPc s]? = some ins at hc
  simpa [hc] using h
end Prologue
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaDiscipline -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Mma
open Cert.Shard3 Cert.Shard4
/-- The CLC poll names the CTA's CLC barrier. -/
theorem clcWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok acq sc, p % 2 = d.cp % 2 ∧
      e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ := by
  obtain ⟨p, ok, sc, hp, he⟩ := clcWait_event_v5_raw hpre hs h hc hf
  exact ⟨p, ok, true, sc, hp, he⟩

/-- The accumulator poll names the thread's accumulator-empty barrier and polls with `ap`. -/
theorem accWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .accWait)
    (hi : Inv d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc,
      .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok acq sc⟩ := by
  obtain ⟨ok, sc, he⟩ := accWait_event_v5 hpre hs hi h hc hf
  exact ⟨ok, true, sc, he⟩

/-- Whether the MMA thread polls at site `s`. -/
@[expose]
def Site.polls : Site → Bool
  | .full _ | .clcWait | .accWait => true
  | _ => false

/-- The instruction at every other site is not a poll. -/
theorem code_notPoll (s : Site) (hs : s.polls = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : ∀ p b off par a sc, ins.op ≠
      .mbarWait p b off par a sc := by
  intro p b off par a sc hop
  cases s with
  | full _ | clcWait | accWait => simp [Site.polls] at hs
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_3); cases hop
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); cases hop
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); cases hop
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); cases hop
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); cases hop
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); cases hop
  | mma s j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_mma_site s j))
    cases hop
  | commit s =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_commit_site s))
    cases hop
  | accCommit => obtain rfl := Option.some.inj (hc.symm.trans code_tc_5); cases hop
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); cases hop
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); cases hop
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); cases hop

/-- Whether slot `s` has been polled in the current trip. -/
@[expose]
def past (site : Site) (s : Fin 4) : Bool :=
  match site with
  | .full s' => decide (s.val < s'.val)
  | .mma s' _ | .commit s' => decide (s.val ≤ s'.val)
  | _ => false

/-- The successful polls on slot `s`'s full barrier, modulo 2 (none before the election). -/
@[expose]
def polledFull (d : D) (s : Fin 4) : Nat :=
  match d.site with
  | .elect => 0
  | site => d.fp + if past site s then 1 else 0

/-- Whether the thread has left (or never entered) the task loop. -/
@[expose]
def Site.done : Site → Bool
  | .exitArrive | .exitWait | .exit => true
  | _ => false

/-- Slot `s`'s full barrier in thread `g`'s CTA. -/
abbrev fullOf (L : Launch) (g : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩

theorem fullOf_eq {L : Launch} {g : Nat} {s s' : Fin 4} : fullOf L g s = fullOf L g s' ↔ s = s' :=
    by
  constructor
  · intro h
    have : L.sharedBase + 8 + 8 * s.val = L.sharedBase + 8 + 8 * s'.val := congrArg Loc.addr h
    exact Fin.ext (by omega)
  · rintro rfl; rfl
end Mma

theorem Prologue.next_mma {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {m : Mma.D}
    (hn : Prologue.next L g p e = some (some (.inr (.mma m)))) :
    m.site = .elect ∨ m.site = .exitArrive := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.mma.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [Prologue.mmaStart]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaEvents -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- The poll at slot `s` names slot `s`'s full barrier in the thread's CTA and the trip's full
parity. -/
theorem full_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩
      d.fp ok acq sc⟩ := by
  obtain ⟨ok, sc, he⟩ := full_event_v5 hpre s hs hi h hc hf
  exact ⟨ok, true, sc, he⟩

/-- The commit at slot `s` resolves to `commitSpec`. -/
theorem commit_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s : Fin 4) (hs : d.site = .commit s) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨d.site.pc, .tc (.commit (commitSpec L g s))⟩ :=
  (commit_event_v5 hpre hg s hs h hc hf).1
end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma

/-! ## MmaCommits -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- Slot `s`'s empty barrier in thread `g`'s CTA. -/
abbrev emptyAt (L : Launch) (g : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩

theorem emptyAt_eq_iff {L : Launch} {g : Nat} {s s' : Fin 4} :
    emptyAt L g s = emptyAt L g s' ↔ s = s' := by
  constructor
  · intro h
    have h' := congrArg Loc.addr h
    simp only at h'
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- The accumulator-full barrier of the MMA warp of parity `w % 2` is not an empty barrier. -/
theorem accLoc_ne_emptyAt (L : Launch) (g w : Nat) (s : Fin 4) :
    (⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩ : Loc) ≠ emptyAt L g s := by
  intro h
  have h' := congrArg Loc.addr h
  simp only at h'
  have := s.isLt
  omega

theorem commitsTo_of_commitSpec {L : Launch} {g : Nat} {e : Event} {s s' : Fin 4}
    (hk : e.kind = .tc (.commit (Mma.commitSpec L g s'))) :
    commitsTo (emptyAt L g s) e = decide (s' = s) := by
  rw [commitsTo_of_kind hk]
  exact decide_eq_decide.mpr emptyAt_eq_iff

/-- Whether an instruction is a Tensor Core commit. -/
@[expose]
def commitOp (op : Op) : Bool :=
  decide (opEventClass op = .tcCommit)

theorem commitsTo_of_notCommit {m : Loc} {e : Event}
    (h : ∀ sp, e.kind ≠ .tc (.commit sp)) : commitsTo m e = false := by
  unfold commitsTo
  split
  · rename_i hk
    exact (h _ hk).elim
  · rfl

theorem commits_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (commitsTo m) = es.countP (commitsTo m) +
      if commitsTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

theorem okPoll_of_kind {m : Loc} {e : Event} {k : TcKind} (hk : e.kind = .tc k) :
    okPoll m e = false := by
  simp [okPoll, sourceWaitSuccess, hk]

theorem notCommit_of_commitOp {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hop : commitOp op = false)
    (hf : Fires pc (eventTmpl Prod L g t op) e o) :
    ∀ sp, e.kind ≠ .tc (.commit sp) := by
  intro sp hk
  have hclass := fires_eventClass hf
  rw [hk] at hclass
  have hc : opEventClass op = .tcCommit := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hclass
    rfl
  simp [commitOp, hc] at hop

namespace Prologue
open Cert.Shard0
/-- No prologue instruction is a Tensor Core commit. -/
theorem code_commitOp (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    commitOp ins.op = false := by
  cases s with
  | shfl => obtain rfl := Option.some.inj (hc.symm.trans code_shfl_0); rfl
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_0); rfl
  | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); rfl
  | alloc => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); rfl
  | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); rfl
  | warpBar => obtain rfl := Option.some.inj (hc.symm.trans code_bar_0); rfl
  | fence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_0); rfl
  | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans code_fence_1); rfl
  | arrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_1); rfl
  | wait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_2); rfl
  | setMaxReg => obtain rfl := Option.some.inj (hc.symm.trans code_setMaxReg_0); rfl
  | roleElect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_1); rfl

/-- A prologue event fires no commit event. -/
theorem notCommit_fires {L : Launch} {g : Nat} {t : TState} (s : Site) {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : ∀ sp, e.kind ≠ .tc (.commit sp) :=
  notCommit_of_commitOp (code_commitOp s hc) hf
end Prologue

namespace Mma
open Cert.Shard3 Cert.Shard4
/-- Whether the MMA thread's site commits to an mbarrier: a slot's commit or the accumulator
commit. -/
@[expose]
def Site.commits : Site → Bool
  | .commit _ | .accCommit => true
  | _ => false

/-- Whether the MMA thread has polled slot `s`'s full barrier in the current trip and not yet
committed for it: the MMAs and the commit of slot `s`. -/
@[expose]
def pendingCommit (m : D) (s : Fin 4) : Bool := match m.site with
  | .mma s' _ | .commit s' => decide (s' = s)
  | _ => false

/-- The instruction at a site that is not a commit is not a Tensor Core commit. -/
theorem code_commitOp (s : Site) (hs : s.commits = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : commitOp ins.op = false := by
  cases s with
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_3); rfl
  | clcWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_15); rfl
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); rfl
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); rfl
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); rfl
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); rfl
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); rfl
  | accWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_16); rfl
  | full s =>
    obtain ⟨_, hcs⟩ := code_full_site s
    obtain rfl := Option.some.inj (hc.symm.trans hcs)
    rfl
  | mma s j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_mma_site s j))
    rfl
  | commit _ => simp [Site.commits] at hs
  | accCommit => simp [Site.commits] at hs
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); rfl
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); rfl
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); rfl

/-- An MMA site that is not a commit fires no commit event. -/
theorem notCommit_fires {L : Launch} {g : Nat} {t : TState} (s : Site) (hs : s.commits = false)
    {ins : Instr} {e : Event} {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : ∀ sp, e.kind ≠ .tc (.commit sp) :=
  notCommit_of_commitOp (code_commitOp s hs hc) hf

/-- The accumulator commit resolves to `accSpec`. -/
theorem accCommit_spec {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨d.site.pc, .tc (.commit (accSpec L g d.w))⟩ :=
  (accCommit_event_v5 hpre hg hs h hc hf).1

/-- The accumulator commit notifies the accumulator-full barrier of its warp's parity. -/
theorem accCommit_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ sp, e = ⟨d.site.pc, .tc (.commit sp)⟩ ∧
      sp.mbar = ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 72⟩ :=
  ⟨_, accCommit_spec hpre hg hs h hc hf, rfl⟩
end Mma
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## PrologueOps -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Prologue
/-- No prologue instruction is a poll. -/
theorem code_notPoll (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    ∀ p b off par a sc, ins.op ≠ .mbarWait p b off par a sc := by
  intro p b off par a sc hop
  cases s with
  | shfl => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0); cases hop
  | elect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0); cases hop
  | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); cases hop
  | alloc => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); cases hop
  | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); cases hop
  | warpBar => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0); cases hop
  | fence => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_0); cases hop
  | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_1); cases hop
  | arrive => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1); cases hop
  | wait => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2); cases hop
  | setMaxReg =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_setMaxReg_0); cases hop
  | roleElect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1); cases hop
end Prologue
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## Machine -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.Flow
noncomputable section
/-! ### Per-role `site` obligations (instruction lookup, non-local, guard holds under `AtD`) -/
private theorem prologue_site_ok (L : Launch) (g : Nat) (p : Prologue.D) :
    ∃ ins, kernel.code[Ref.refPcs.proPc p.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Prologue.AtD L g p t → guardHolds t ins.guard = .ok true := by
  obtain ⟨s, w⟩ := p
  cases s with
  | shfl => exact ⟨_, Cert.Shard0.code_shfl_0, rfl, fun _ _ => rfl⟩
  | elect => exact ⟨_, Cert.Shard0.code_elect_0, rfl, fun _ _ => rfl⟩
  | init i => exact ⟨_, Prologue.code_init i, rfl, fun _ _ => rfl⟩
  | alloc => exact ⟨_, Cert.Shard0.code_tc_0, rfl, fun _ _ => rfl⟩
  | allocWrite => exact ⟨_, Cert.Shard0.code_tc_0, rfl, fun _ _ => rfl⟩
  | warpBar => exact ⟨_, Cert.Shard0.code_bar_0, rfl, fun _ _ => rfl⟩
  | fence => exact ⟨_, Cert.Shard0.code_fence_0, rfl, fun _ _ => rfl⟩
  | fenceInit => exact ⟨_, Cert.Shard0.code_fence_1, rfl, fun _ _ => rfl⟩
  | arrive => exact ⟨_, Cert.Shard0.code_bar_1, rfl, fun _ _ => rfl⟩
  | wait => exact ⟨_, Cert.Shard0.code_bar_2, rfl, fun _ _ => rfl⟩
  | setMaxReg => exact ⟨_, Cert.Shard0.code_setMaxReg_0, rfl, fun _ _ => rfl⟩
  | roleElect => exact ⟨_, Cert.Shard0.code_elect_1, rfl, fun _ _ => rfl⟩

private theorem mma_site_ok (L : Launch) (g : Nat) (m : Mma.D) :
    ∃ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Mma.AtD L g m t → guardHolds t ins.guard = .ok true := by
  have mk : ∀ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins → ins.op.isLocal = false →
      ∃ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins ∧ ins.op.isLocal = false ∧
        ∀ t, Mma.AtD L g m t → guardHolds t ins.guard = .ok true := by
    intro ins hc hl
    refine ⟨ins, hc, hl, fun t ht => ?_⟩
    obtain ⟨ins', hc', -, hgd⟩ := Mma.guardOk ht
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact hgd
  obtain ⟨s, w, q, fp, ap, cp, resp, x⟩ := m
  cases s with
  | elect => exact mk _ Cert.Shard3.code_elect_3 rfl
  | clcWait => exact mk _ Cert.Shard3.code_mbarWait_15 rfl
  | clcLoad => exact mk _ Cert.Shard3.code_load_2 rfl
  | clcStatus => exact mk _ Cert.Shard3.code_clc_5 rfl
  | clcFirst => exact mk _ Cert.Shard3.code_clc_6 rfl
  | clcFence => exact mk _ Cert.Shard3.code_fence_4 rfl
  | ack => exact mk _ Cert.Shard3.code_mbarArrive_11 rfl
  | accWait => exact mk _ Cert.Shard3.code_mbarWait_16 rfl
  | full s =>
    match s with
    | ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_17 rfl
    | ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_18 rfl
    | ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_19 rfl
    | ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_20 rfl
  | mma s j =>
    match s, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_0 rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_1 rfl
    | ⟨0, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_2 rfl
    | ⟨0, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_3 rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_4 rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_5 rfl
    | ⟨1, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_6 rfl
    | ⟨1, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_7 rfl
    | ⟨2, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_8 rfl
    | ⟨2, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_9 rfl
    | ⟨2, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_10 rfl
    | ⟨2, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_11 rfl
    | ⟨3, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_12 rfl
    | ⟨3, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_13 rfl
    | ⟨3, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_14 rfl
    | ⟨3, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_15 rfl
  | commit s =>
    match s with
    | ⟨0, _⟩ => exact mk _ Cert.Shard3.code_tc_1 rfl
    | ⟨1, _⟩ => exact mk _ Cert.Shard3.code_tc_2 rfl
    | ⟨2, _⟩ => exact mk _ Cert.Shard3.code_tc_3 rfl
    | ⟨3, _⟩ => exact mk _ Cert.Shard3.code_tc_4 rfl
  | accCommit => exact mk _ Cert.Shard3.code_tc_5 rfl
  | exitArrive => exact mk _ Cert.Shard4.code_bar_20 rfl
  | exitWait => exact mk _ Cert.Shard4.code_bar_21 rfl
  | exit => exact mk _ Cert.Shard4.code_exit_0 rfl

private theorem sched_site_ok (L : Launch) (g : Nat) (sd : Scheduler.D) :
    ∃ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Scheduler.AtD L g sd t → guardHolds t ins.guard = .ok true := by
  have mk : ∀ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins → ins.op.isLocal = false →
      ∃ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins ∧ ins.op.isLocal = false ∧
        ∀ t, Scheduler.AtD L g sd t → guardHolds t ins.guard = .ok true :=
    fun ins hc hl => ⟨ins, hc, hl, fun _ ht => Scheduler.guardOk ht hc⟩
  obtain ⟨s, ap, cp, resp, x⟩ := sd
  cases s with
  | elect => exact mk _ Cert.Shard2.code_elect_2 rfl
  | ackWait => exact mk _ Cert.Shard2.code_mbarWait_13 rfl
  | tryCancel => exact mk _ Cert.Shard2.code_clc_2 rfl
  | arriveTx => exact mk _ Cert.Shard2.code_mbarArrive_9 rfl
  | clcWait => exact mk _ Cert.Shard2.code_mbarWait_14 rfl
  | clcLoad => exact mk _ Cert.Shard2.code_load_1 rfl
  | clcStatus => exact mk _ Cert.Shard2.code_clc_3 rfl
  | clcFirst => exact mk _ Cert.Shard2.code_clc_4 rfl
  | clcFence => exact mk _ Cert.Shard2.code_fence_3 rfl
  | ack => exact mk _ Cert.Shard2.code_mbarArrive_10 rfl
  | exitArrive => exact mk _ Cert.Shard4.code_bar_20 rfl
  | exitWait => exact mk _ Cert.Shard4.code_bar_21 rfl
  | exit => exact mk _ Cert.Shard4.code_exit_0 rfl

/-! ### Register-anchor bridges between Prologue handoffs and role `AtD` predicates -/
private theorem reg_cons_tid : Prologue.regTid = Consumer.rTid := by decide +kernel
private theorem reg_cons_warp : Prologue.regWarp = Consumer.rWarp := by decide +kernel
private theorem reg_cons_param2 : Prologue.regParam2 = Consumer.rParam2 := by decide +kernel

private theorem reg_sched_warp : Prologue.regWarp = Scheduler.rWarp := by decide +kernel
private theorem reg_sched_mask : Prologue.regSchedElectMask = Scheduler.rElectMask := by
  decide +kernel
private theorem reg_sched_flag : Prologue.regSchedElectFlag = Scheduler.rElectFlag := by
  decide +kernel

private theorem reg_mma_w : Prologue.regWarp = Mma.rW := by decide +kernel
private theorem reg_mma_mask : Prologue.regMmaElectMask = Mma.rElectMask := by decide +kernel
private theorem reg_mma_flag : Prologue.regMmaElectFlag = Mma.rElectFlag := by decide +kernel
private theorem reg_mma_exit : Prologue.regExitNonZeroWarp = Mma.rExitPred := by decide +kernel

private theorem reg_loader_warp : Prologue.regWarp = Loader.rWarp := by decide +kernel
private theorem reg_loader_p0 : Prologue.regParam0 = Loader.rParamA := by decide +kernel
private theorem reg_loader_p1 : Prologue.regParam1 = Loader.rParamB := by decide +kernel
private theorem reg_loader_full0 : Prologue.regLoaderFull0 = Loader.rFullPtr 0 := by decide +kernel
private theorem reg_loader_cp : Prologue.regLoaderCp = Loader.rCp := by decide +kernel
private theorem reg_loader_row0 : Prologue.regLoaderRowA0 = Loader.rRow0 := by decide +kernel
private theorem reg_loader_row1 : Prologue.regLoaderRowA1 = Loader.rRow1 := by decide +kernel
private theorem reg_loader_colB : Prologue.regLoaderColB = Loader.rColB := by decide +kernel
private theorem reg_loader_q : Prologue.regLoaderQ = Loader.rQ := by decide +kernel
private theorem reg_loader_smem : Prologue.regLoaderSmem = Loader.rShared 0 := by decide +kernel
private theorem reg_loader_waddr : Prologue.regLoaderWait0Addr = Loader.rWaitAddr 0 := by
  decide +kernel
private theorem reg_loader_wpar : Prologue.regLoaderWait0Par = Loader.rWaitPar 0 := by
  decide +kernel
private theorem reg_loader_exit : Prologue.regExitNonZeroWarp = Loader.rExitPred := by
  decide +kernel

/-! ### Prologue step (intra-prologue + 4 role handoffs) -/
private theorem step_prologue {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {p : Prologue.D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hat : Prologue.AtD L g p t) (hi : Prologue.Inv p)
    (hc : kernel.code[Ref.refPcs.proPc p.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc p.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (Prologue.next L g p e = some none ∨
      ∃ d' t', Prologue.next L g p e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ (code L g).Good (some d') t') := by
  cases hn : Prologue.next L g p e with
  | none =>
    exfalso
    obtain ⟨s, w⟩ := p
    cases s with
    | alloc =>
      obtain ⟨he, -⟩ := Prologue.event_alloc hpre rfl hat hc hf
      rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn
    | roleElect =>
      obtain ⟨inst, leader, he, -⟩ := Prologue.event_roleElect rfl hat hc hf
      rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn
    | shfl =>
      obtain ⟨recv, ok, he, -⟩ := Prologue.event_shfl hpre rfl hat hc hf
      rw [he] at hn; cases recv <;> simp [Prologue.next] at hn; split_ifs at hn
    | elect | init _ | allocWrite | warpBar | fence | fenceInit | arrive | wait | setMaxReg =>
      simp [Prologue.next] at hn; repeat' split_ifs at hn
  | some opt =>
    cases opt with
    | none => exact .inl rfl
    | some d' =>
      rcases d' with p' | r
      · obtain ⟨t', hrt, hat', hi'⟩ := Prologue.step_pro hpre hg hi hat hc hf hn
        exact .inr ⟨.inl p', t', rfl, hrt, hat', hi'⟩
      · obtain ⟨s, w⟩ := p
        cases s with
        | wait =>
          simp only [Prologue.next] at hn
          split_ifs at hn with h1 h2
          · cases hn
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            obtain ⟨hw8, hwt⟩ := h2
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, htid, hw, hp2, -, -⟩ :=
              Prologue.handoff_cons hw8 hwt hat hc hf
            have htid256 : Consumer.tidOf L g < 256 := by omega
            refine .inr ⟨.inr (.cons Prologue.consStart), t', rfl, hrt,
              ⟨hpc, hsub, hacc, hflt, ?_, trivial⟩, ?_, htid256, ?_⟩
            · exact ⟨reg_cons_tid ▸ htid, reg_cons_warp ▸ hw, reg_cons_param2 ▸ hp2⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · intro h; simp [Prologue.consStart] at h
          · cases hn
        | setMaxReg =>
          simp only [Prologue.next] at hn
          split_ifs at hn with h11 h10 h89
          · cases hn
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst h10
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hmask, hflag, hw, -⟩ :=
              Prologue.handoff_sched hat hc hf
            refine .inr ⟨.inr (.sched Prologue.schedStart), t', rfl, hrt,
              ⟨hpc, hsub, hacc, hflt, reg_sched_warp ▸ hw, reg_sched_mask ▸ hmask,
                reg_sched_flag ▸ hflag⟩, ⟨by decide, by decide, by decide⟩, ?_⟩
            intro h; simp [Prologue.schedStart] at h
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            obtain ⟨hlead, hnon⟩ := Prologue.handoff_mma hpre h89 hat hc hf
            cases hl : Loader.leader L g
            · obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hexit, -⟩ := hnon hl
              refine .inr ⟨.inr (.mma (Prologue.mmaStart L g w)), t', rfl, hrt, ?_, ?_⟩
              · simp only [Prologue.mmaStart, hl, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hpc, hsub, hacc, hflt, by
                  simp only [Mma.SiteRegs]; rw [← reg_mma_exit]; exact hexit⟩
              · refine ⟨?_, ?_, ?_⟩
                · refine ⟨h89, by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart]⟩
                · intro h; simp [Prologue.mmaStart, hl] at h
                · simp [Mma.Lead, Prologue.mmaStart, hl]
            · obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hmask, hflag, hw, -⟩ := hlead hl
              refine .inr ⟨.inr (.mma (Prologue.mmaStart L g w)), t', rfl, hrt, ?_, ?_⟩
              · simp only [Prologue.mmaStart, hl, ↓reduceIte]
                exact ⟨hpc, hsub, hacc, hflt, by
                  simp only [Mma.SiteRegs]
                  exact ⟨by rw [← reg_mma_w]; exact hw, by rw [← reg_mma_flag]; exact hflag,
                    by rw [← reg_mma_mask]; exact hmask⟩⟩
              · refine ⟨?_, ?_, ?_⟩
                · refine ⟨h89, by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart]⟩
                · intro h; simp [Prologue.mmaStart, hl] at h
                · simp only [Mma.Lead, Prologue.mmaStart, hl, ↓reduceIte]
                  exact .inr (.inr (.inr (by simpa [Loader.leader] using hl)))
          · cases hn
        | roleElect =>
          obtain ⟨inst, leader, he, -⟩ := Prologue.event_roleElect rfl hat hc hf
          rw [he] at hn
          simp only [Prologue.next] at hn
          split_ifs at hn with hw11 hlane
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst hw11
            obtain ⟨_, leader', he', heq, -⟩ := Prologue.handoff_loader hpre hg hat hc hf
            have hld : leader' = leader := by
              rw [he] at he'
              exact (Kind.elect.inj (Event.mk.inj he').2).2.2.symm
            subst hld
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hwaddr, hwpar, -, hfull0, -, -, hrow0,
              hrow1, hcolB, hq, hcp, hsmem, hp0, hp1, -, hw⟩ := heq hlane
            have hm : Loader.claimM (g / L.block) < 16 := by
              simp only [Loader.claimM]; split_ifs <;> omega
            have hn' : Loader.claimN (g / L.block) < 32 := by
              simp only [Loader.claimN]; split_ifs <;> omega
            refine .inr ⟨.inr (.loader (Prologue.loaderStart L g)), t', rfl, hrt, ?_, ?_, ?_⟩
            · refine ⟨hpc, hsub, hacc, hflt, ⟨⟨reg_loader_warp ▸ hw, reg_loader_p0 ▸ hp0,
                reg_loader_p1 ▸ hp1, reg_loader_full0 ▸ hfull0, reg_loader_cp ▸ hcp⟩,
                reg_loader_row0 ▸ hrow0, reg_loader_row1 ▸ hrow1, reg_loader_colB ▸ hcolB,
                reg_loader_q ▸ hq⟩, reg_loader_smem ▸ hsmem, reg_loader_waddr ▸ hwaddr,
                reg_loader_wpar ▸ hwpar, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega,
                ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
            · have hcl : g / L.block < 1024 := hpre.grid ▸ cta_lt hpre hg
              exact ⟨hm, hn', by simp [Prologue.loaderStart], by simp [Prologue.loaderStart],
                by simp [Prologue.loaderStart], by simp [Prologue.loaderStart]; omega⟩
            · intro b h; simp [Prologue.loaderStart] at h
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst hw11
            obtain ⟨_, leader', he', -, hne⟩ := Prologue.handoff_loader hpre hg hat hc hf
            have hld : leader' = leader := by
              rw [he] at he'
              exact (Kind.elect.inj (Event.mk.inj he').2).2.2.symm
            subst hld
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hexit, -⟩ := hne hlane
            refine .inr ⟨.inr (.loader Prologue.loaderIdle), t', rfl, hrt, ?_, ?_, ?_⟩
            · simp only [Prologue.loaderIdle]
              exact ⟨hpc, hsub, hacc, hflt, reg_loader_exit ▸ hexit⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            · intro b h; simp [Prologue.loaderIdle] at h
          · cases hn
        | shfl =>
          obtain ⟨recv, ok, he, -⟩ := Prologue.event_shfl hpre rfl hat hc hf
          rw [he] at hn; cases recv <;> simp [Prologue.next] at hn; split_ifs at hn <;> cases hn
        | alloc =>
          obtain ⟨he, -⟩ := Prologue.event_alloc hpre rfl hat hc hf
          rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn <;> cases hn
        | elect | init _ | allocWrite | warpBar | fence | fenceInit | arrive =>
          simp [Prologue.next] at hn; repeat' (split_ifs at hn <;> try cases hn)

/-! ### Top-level code-machine soundness -/
/-- Every thread of a launch satisfying the precondition is simulated by its code machine. -/
theorem sound {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : (code L g).Sound where
  start := Prologue.start_atD (g := g) hpre
  steps := by
    intro d
    constructor
    · intro _
      rcases d with p | (l | m | s | c)
      · exact prologue_site_ok L g p
      · exact ⟨Loader.siteInstr l.site, Loader.code_site l.site,
          Loader.siteInstr_isLocal_false l.site, fun _ h => Loader.guardOk h⟩
      · exact mma_site_ok L g m
      · exact sched_site_ok L g s
      · exact Consumer.site_guardOk L g c
    · intro t e u ins hat hi hc hf
      rcases d with p | (l | m | s | c)
      · exact .inl (step_prologue hpre hg hat hi hc hf)
      · rcases Loader.step_loader hpre hg hi hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi', hal'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.loader d'), t', by simp [code, hn], hr, hat', hi', hal'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · obtain ⟨hm, hq, hl⟩ := hi
        rcases Mma.step_mma hpre hg hm hq hl hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi', hq', hl'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.mma d'), t', by simp [code, hn], hr, hat', hi', hq', hl'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · rcases Scheduler.step_sched hpre hg hi hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.sched d'), t', by simp [code, hn], hr, hat', hi'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · obtain ⟨hcInv, htid, -⟩ := hi
        rcases Consumer.step_cons rfl hpre hg htid hcInv hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.cons d'), t', by simp [code, hn], hr, hat', hi', htid,
            Consumer.next_ackFirst hn⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## Fire -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- **A thread whose run ends in a machine state fires the event of its site's kind**: after
local steps it is at a concrete state of the machine state, whose template is undefined
behaviour or of the site's kind. -/
theorem fire_fact {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD} {t : TState}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hr : Run kernel Prod L g {} (X.tr g) (some t)) :
    ∃ t1 m, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ (code L g).AtD d t1 ∧
      out kernel Prod L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl L g (nextKind d) m) := by
  obtain ⟨t1, ins, hl, hat, -, hc, hout⟩ := V5.Frame.end_at (fun _ => sound hpre) hg hr hσ
    (.inl rfl)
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

/-! ## WaitAcquire -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- The kernel's polls are CTA-scope acquire polls and its arrivals CTA-scope release arrivals
(decided on the code). -/
theorem kernel_sync_flags :
    kernel.code.all (fun ins => match ins.op with
      | .mbarWait _ _ _ _ a sc => a && sc == .cta
      | .mbarArrive _ _ _ _ _ r sc _ => r && sc == .cta
      | _ => true) = true := by
  decide +kernel

/-- A poll of a thread followed by its machine is a cluster-scope acquire poll, and an arrival
a cluster-scope release arrival. -/
theorem sync_flags {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) = some (some d)) :
    (∀ m p ok acq sc, e.kind = .wait m p ok acq sc → acq = true ∧ sc = .cluster) ∧
    (∀ m tx c rel sc, e.kind = .arrive m tx c rel sc → rel = true ∧ sc = .cluster) := by
  obtain ⟨_, hfo⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hg).fired_at he hσ
  obtain ⟨t, ins, ht, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hfo (.inl rfl)
  have h := List.all_eq_true.mp kernel_sync_flags ins (List.mem_of_getElem? hc)
  rw [← (code L g).atD_pc ht] at hc
  refine ⟨fun m p ok acq sc hk => ?_, fun m tx c rel sc hk => ?_⟩
  · obtain ⟨p', b, off, par, sc0, hop, hw⟩ := fires_wait_flags hfire hk
    rw [hop] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, hw (prod_scope_at hc (by rw [hop]; rfl)) h.1 h.2⟩
  · obtain ⟨b, off, tx', c', cl, sc0, st, hop, hw⟩ := fires_arrive_flags hfire hk
    rw [hop] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, hw (prod_scope_at hc (by rw [hop]; rfl)) h.1 h.2⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## MmaLead -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
theorem Prologue.next_mma_lead {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {m : Mma.D}
    (hn : Prologue.next L g p e = some (some (.inr (.mma m)))) : Mma.Lead L g m := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.mma.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp only [Prologue.mmaStart, Mma.Lead, Loader.leader]
  all_goals by_cases h : g / L.block % 2 = 0 <;> simp [h]

/-- Every MMA state a thread reaches is on its cluster's leader CTA or in the common exit. -/
theorem mma_lead {L : Launch} {g : Nat} {es : List Event} {m : Mma.D}
    (h : (code L g).toMachine.after (some (code L g).init) es = some (some (.inr (.mma m)))) :
    Mma.Lead L g m := by
  refine Machine.after_induction (M := (code L g).toMachine)
    (fun σ _ => ∀ m, σ = some (.inr (.mma m)) → Mma.Lead L g m) ?_ ?_ es _ h m rfl
  · intro m hm
    cases hm
  · intro σ es e σ' hq hn m hm
    subst hm
    rcases σ with _ | (p | (l | m0 | s | c))
    · simp [SiteMachine.toMachine] at hn
    · exact Prologue.next_mma_lead hn
    all_goals simp only [SiteMachine.toMachine, code, Option.map_eq_some_iff] at hn
    all_goals obtain ⟨o, ho, h'⟩ := hn
    all_goals cases o <;> simp at h'
    subst h'
    exact Mma.next_lead (hq m0 rfl) ho
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## NoNc -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
private theorem mem_load_form {a : MemAccess} {k : NextKind}
    (hload : a.kind = .load) (hk : kindOp k (.mem a) = true) :
    (a.sem = .weak ∨ a.sem = .acquire) ∧ a.nc = false := by
  obtain ⟨kind, _, sem, _, _, _, _, nc, _, _, _, _, _⟩ := a
  cases hload
  cases k <;> cases sem <;> cases nc <;> simp [kindOp] at hk ⊢

/-- No event of a followed thread is a non-coherent read. -/
theorem no_nc {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) {a : Acc} {bs : List (Option Byte)} :
    e.kind ≠ .nc a bs := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ
    (.inl rfl)
  intro hnc
  have hcls := fires_eventClass hfire
  rw [hnc] at hcls
  have hload : opEventClass ins.op = .load := by
    cases h : opEventClass ins.op <;> simp [h, EventInClass] at hcls
    rfl
  have hsite := site_kindOp d hc
  cases hop : ins.op <;> simp [hop, opEventClass] at hload
  case warp w =>
    cases hkind : w.kind <;> simp [hkind] at hload
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at hload
  case mem ma =>
    have hkind : ma.kind = .load := by
      cases hm : ma.kind <;> simp [hm] at hload ⊢
    rw [hop] at hsite hfire
    obtain ⟨hsem, hnc'⟩ := mem_load_form hkind hsite
    rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t) (.mem ma) with
      ⟨f, ht⟩ | hev
    · rw [ht] at hfire
      rw [hfire.1] at hnc
      cases hnc
    · obtain ⟨r, c, ht⟩ : ∃ r c, eventTmpl Prod L g t (.mem ma) = .read r c := by
        rcases hsem with hsem | hsem
        · obtain ⟨r, c, ht, -⟩ := (by simpa only [OpEv, hkind, hsem, hnc'] using hev :
            ∃ r c, eventTmpl Prod L g t (.mem ma) = .read r c ∧ r.acquire = false)
          exact ⟨r, c, ht⟩
        · simpa only [OpEv, hkind, hsem, hnc'] using hev
      rw [ht] at hfire
      obtain ⟨_, _, he', _⟩ := hfire
      rw [he'] at hnc
      cases hnc
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## RoleRun -/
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

/-! ## RegStep -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- A consumer never returns to its first site. -/
theorem Consumer.next_site_ne {c c' : Consumer.D} {e : Event}
    (h : Consumer.next L g c e = some (some c')) : c'.site ≠ .setMaxReg := by
  obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  cases site <;> simp only [Consumer.next] at h
  all_goals repeat' (first | split_ifs at h | split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at h; obtain ⟨_, -, rfl⟩ :=
    h))
  all_goals (try subst h)
  all_goals simp

/-- A prologue step off the request site keeps the state's request count. -/
theorem Prologue.next_regOps {p : Prologue.D} {e : Event} {d' : ThreadD}
    (hn : Prologue.next L g p e = some (some d')) (hs : p.site ≠ .setMaxReg) :
    ThreadD.regOps (Sum.inl p) = d'.regOps := by
  obtain ⟨site, w⟩ := p
  cases site
  case setMaxReg => exact absurd rfl hs
  all_goals
    simp only [Prologue.next] at hn
    repeat' split at hn
  all_goals first
    | (cases hn; done)
    | (cases hn; simp [ThreadD.regOps, Prologue.afterInits, Prologue.afterElect]; done)
    | (cases hn; simp [ThreadD.regOps, Prologue.consStart, Prologue.afterInits,
        Prologue.afterElect]; try (split_ifs <;> simp_all))

/-- Whether an instruction requests a register adjustment. -/
@[expose]
def setMaxRegOp (op : Op) : Bool := isSetMaxRegClass (opEventClass op)

private theorem fires_of_setMaxReg_op {t : TState} {o : Option TState}
    {inc : Bool} {n pc : Nat} {e : Event} (hv : SetMaxNReg.validCount n = true)
    (hf : Fires pc (eventTmpl Prod L g t (.setMaxReg inc n)) e o) :
    ∃ inst, e = ⟨pc, .setMaxReg inc n inst⟩ := by
  rw [setMaxReg_tmpl hv] at hf
  obtain ⟨inst, he, -⟩ := hf
  exact ⟨inst, he⟩

/-- The kernel's register adjustments are at its two request sites (decided on the code, in one
pass). -/
theorem kernel_reg_pcs :
    OpPcsFast kernel.code setMaxRegOp [Prologue.Site.setMaxReg.pc, Consumer.Site.setMaxReg.pc] =
      true := by
  decide +kernel

/-- A register request fires at a register request site. -/
theorem reg_site {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (h : isSetMaxReg e = true) :
    d.AtSetMaxReg := by
  unfold isSetMaxReg at h
  split at h
  · rename_i inc n inst hk
    have hclass := fires_eventClass hf
    rw [hk] at hclass
    have hop : setMaxRegOp ins.op = true := by
      cases hcls : opEventClass ins.op <;>
        simp [hcls, EventInClass, setMaxRegOp, isSetMaxRegClass] at hclass ⊢
    have hpc := OpPcsFast.mem kernel_reg_pcs hc hop
    clear hc hf hk hop h
    rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
        ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
    all_goals change site.pc ∈ _ at hpc
    all_goals (cases site <;> first
      | (simp [ThreadD.AtSetMaxReg]; done)
      | (exfalso; clear * - hpc; revert hpc; decide +revert))
  · cases h

/-- A state at its register request fires it: the request of its site. -/
theorem reg_fire {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : d.AtSetMaxReg) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst, e = ⟨d.regRequest.1, .setMaxReg d.regRequest.2.1 d.regRequest.2.2 inst⟩ := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change site = .setMaxReg at hat
    subst hat
    change kernel.code[Cert.Shard0.pc_setMaxReg_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_setMaxReg_0)
    exact fires_of_setMaxReg_op (n := 56) (by decide) hf
  · exact hat.elim
  · exact hat.elim
  · exact hat.elim
  · change site = .setMaxReg at hat
    subst hat
    change kernel.code[Cert.Shard4.pc_setMaxReg_1]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_1)
    exact fires_of_setMaxReg_op (n := 224) (by decide) hf

/-- **A step keeps the register requests**: the requests of a thread's events count its state's. -/
theorem reg_step {d d' : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next d e = some (some d')) (hq : regOps pre = d.regOps) :
    regOps (pre ++ [e]) = d'.regOps := by
  have hsnoc : regOps (pre ++ [e]) = regOps pre + (if isSetMaxReg e then 1 else 0) := by
    simp [regOps, List.countP_append]
  rw [hsnoc, hq]
  by_cases hat : d.AtSetMaxReg
  · obtain ⟨inst, he⟩ := reg_fire hat hc hf
    have hse : isSetMaxReg e = true := by rw [he]; rfl
    simp only [hse, ↓reduceIte]
    rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
        ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
    · change site = .setMaxReg at hat
      subst hat
      change Prologue.next L g ⟨.setMaxReg, w⟩ e = some (some d') at hn
      simp only [Prologue.next] at hn
      repeat' split at hn
      all_goals first
        | (cases hn; done)
        | (cases hn; simp [ThreadD.regOps])
    · exact hat.elim
    · exact hat.elim
    · exact hat.elim
    · change site = .setMaxReg at hat
      subst hat
      obtain ⟨c', hn', rfl⟩ := next_of_cons hn
      have := Consumer.next_site_ne hn'
      simp [ThreadD.regOps, this]
  · have hne : isSetMaxReg e = false := by
      by_contra h
      exact hat (reg_site hc hf (by simpa using h))
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
        ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
    · exact Prologue.next_regOps hn (by simpa [ThreadD.AtSetMaxReg] using hat)
    · obtain ⟨l', -, rfl⟩ := next_of_loader hn; rfl
    · obtain ⟨m', -, rfl⟩ := next_of_mma hn; rfl
    · obtain ⟨s', -, rfl⟩ := next_of_sched hn; rfl
    · obtain ⟨c', hn', rfl⟩ := next_of_cons hn
      have := Consumer.next_site_ne hn'
      have hat' : ¬ site = .setMaxReg := by simpa [ThreadD.AtSetMaxReg] using hat
      simp [ThreadD.regOps, this, hat']
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TmemStep -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The kernel's paired Tensor Memory instructions are at its three sites (decided on the code,
in one pass). -/
theorem kernel_tmem_pcs :
    OpPcsFast kernel.code tmemOp
      [Prologue.Site.alloc.pc, Consumer.Site.relinquish.pc, Consumer.Site.dealloc.pc] =
      true := by
  decide +kernel

/-- A state at a paired Tensor Memory site is at that site's instruction, whose template fires
the operation or undefined behaviour. -/
theorem tmem_tmpl {d : ThreadD} {t : TState} {ins : Instr} (hat : (code L g).AtD d t)
    (h : d.AtTmem) (hc : kernel.code[(code L g).pc d]? = some ins) :
    TmemTmpl .two (eventTmpl Prod L g t ins.op) := by
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .alloc at h
    subst h
    change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    exact tmemTmpl_alloc (by simpa [code, Prologue.sub] using hat.2.1)
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · rcases h with h | h
    · change kernel.code[c.site.pc]? = some ins at hc
      rw [h] at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_38)
      exact tmemTmpl_relinquish
    · change kernel.code[c.site.pc]? = some ins at hc
      rw [h] at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
      exact tmemTmpl_dealloc

/-- A paired Tensor Memory operation fires at a state at one: the allocation, not its write. -/
theorem tmem_site {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD d t) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o) (h : isTmemOp e = true) :
    d.AtTmem := by
  unfold isTmemOp at h
  split at h
  · rename_i grp dst act hk
    have hop := fires_resource_op hf hk
    have hpc := OpPcsFast.mem kernel_tmem_pcs hc hop
    rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w', q, fp, ap, cp, r, x⟩ |
        ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
    · change site.pc ∈ _ at hpc
      cases site
      case alloc => rfl
      case allocWrite =>
        exfalso
        change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
        have h1 := (fires_tcAlloc_resource hf hk).1
        have h2 : t.sub = 1 := by simpa [code, Prologue.sub] using hat.2.1
        omega
      all_goals (exfalso; clear * - hpc; revert hpc; decide +revert)
    all_goals change site.pc ∈ _ at hpc
    all_goals (cases site <;> first
      | (simp [ThreadD.AtTmem]; done)
      | (exfalso; clear * - hpc; revert hpc; decide +revert))
  · cases h

/-- The count and the warp of the paired Tensor Memory operations. -/
@[expose]
def TmemInv (w0 : Bool) (d : ThreadD) (es : List Event) : Prop :=
  (NoUb es → tmemOps es = d.tmemOps w0) ∧ d.TmemWarp w0

theorem NoUb.of_append {es : List Event} {e : Event} (h : NoUb (es ++ [e])) :
    NoUb es ∧ ∀ f, e.kind ≠ .ub f :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), h e (List.mem_append_right _ (by simp))⟩

/-- A prologue step off the allocation keeps the count and the warp. -/
theorem Prologue.next_tmem {p : Prologue.D} {e : Event} {d' : ThreadD} {w0 : Bool}
    (hw0 : w0 = decide (g % L.block / 32 = 0))
    (hn : Prologue.next L g p e = some (some d')) (hs : p.site ≠ .alloc)
    (hw : ThreadD.TmemWarp w0 (.inl p)) :
    d'.tmemOps w0 = ThreadD.tmemOps w0 (.inl p) ∧ d'.TmemWarp w0 := by
  subst hw0
  obtain ⟨site, w⟩ := p
  simp only [ThreadD.TmemWarp] at hw
  cases site
  case alloc => exact absurd rfl hs
  all_goals
    simp only [Prologue.next] at hn
    repeat' split at hn
  all_goals first
    | (cases hn; done)
    | (cases hn
       simp_all [ThreadD.tmemOps, ThreadD.TmemWarp, Prologue.afterInits, Prologue.afterElect,
         Prologue.consStart, Consumer.tidOf]; done)
    | (cases hn
       simp_all [ThreadD.tmemOps, ThreadD.TmemWarp, Prologue.afterInits, Prologue.afterElect]
       omega)
    | (cases hn
       simp_all [ThreadD.tmemOps, ThreadD.TmemWarp, Prologue.afterInits, Prologue.afterElect]
       split_ifs <;> simp_all)

/-- A consumer step off the relinquishment and the deallocation keeps the count and the warp. -/
theorem Consumer.next_tmem {c c' : Consumer.D} {e : Event} {w0 : Bool}
    (hw0 : w0 = decide (g % L.block / 32 = 0))
    (hn : Consumer.next L g c e = some (some c')) (hs : c.site ≠ .relinquish)
    (hs' : c.site ≠ .dealloc) (hw : ThreadD.TmemWarp w0 (.inr (.cons c))) :
    ThreadD.tmemOps w0 (.inr (.cons c')) = ThreadD.tmemOps w0 (.inr (.cons c)) ∧
      ThreadD.TmemWarp w0 (.inr (.cons c')) := by
  subst hw0
  obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
  simp only [ThreadD.TmemWarp] at hw
  simp only at hs hs'
  cases site <;> simp only [Consumer.next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals (try subst hn)
  all_goals (try simp_all [ThreadD.tmemOps, ThreadD.TmemWarp, Consumer.tidOf])
  all_goals (split_ifs <;> omega)

/-- **A step keeps the paired Tensor Memory operations**: the operations of a thread's events
without undefined behaviour count its state's, and only warp 0 holds the states around them. -/
theorem tmem_step {d d' : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {pre : List Event} (hat : (code L g).AtD d t) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl Prod L g t ins.op) e o)
    (hn : (code L g).next d e = some (some d'))
    (hq : TmemInv (decide (g % L.block / 32 = 0)) d pre) :
    TmemInv (decide (g % L.block / 32 = 0)) d' (pre ++ [e]) := by
  obtain ⟨hcnt, hw⟩ := hq
  have hsnoc : tmemOps (pre ++ [e]) = tmemOps pre + (if isTmemOp e then 1 else 0) := by
    simp [tmemOps, List.countP_append]
  by_cases hat' : d.AtTmem
  · -- the operation, or undefined behaviour
    rcases fires_tmemTmpl (tmem_tmpl hat hat' hc) hf with ⟨f, rfl⟩ | ⟨dst, act, rfl⟩
    · refine ⟨fun hnu => ?_, ?_⟩
      · exact absurd rfl ((NoUb.of_append hnu).2 f)
      · rcases d with ⟨site, w⟩ | (l | m | s | c)
        · change site = .alloc at hat'
          subst hat'
          simp [code, Prologue.next] at hn
        · exact hat'.elim
        · exact hat'.elim
        · exact hat'.elim
        · obtain ⟨c', hn', rfl⟩ := next_of_cons hn
          rcases hat' with h | h <;>
            · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
              simp only at h
              subst h
              simp only [Consumer.next, Option.some.injEq] at hn'
              subst hn'
              simp only [ThreadD.TmemWarp] at hw ⊢
              simp_all
    · simp only [isTmemOp, ↓reduceIte] at hsnoc
      rcases d with ⟨site, w⟩ | (l | m | s | c)
      · change site = .alloc at hat'
        subst hat'
        change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
        obtain ⟨-, -, n, -, rfl⟩ := fires_tcAlloc_resource hf rfl
        replace hn : Prologue.next L g ⟨.alloc, w⟩
            ⟨Cert.Shard0.pc_tc_0, .tc (.resource .two dst (.alloc n.toNat))⟩ = some (some d') := hn
        simp only [Prologue.next] at hn
        have hw0 : w = 0 := hw (.inl rfl)
        split_ifs at hn
        all_goals
          cases hn
          refine ⟨fun hnu => ?_, fun _ => hw0⟩
          rw [hsnoc, hcnt (NoUb.of_append hnu).1]
          simp [ThreadD.tmemOps]
      · exact hat'.elim
      · exact hat'.elim
      · exact hat'.elim
      · obtain ⟨c', hn', rfl⟩ := next_of_cons hn
        have hw' : decide (g % L.block / 32 = 0) = true :=
          hw (by rcases hat' with h | h <;> simp [h])
        have h32 : g % L.block < 32 := by simpa using hw'
        rcases hat' with h | h <;>
          · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
            simp only at h
            subst h
            simp only [Consumer.next, Option.some.injEq] at hn'
            subst hn'
            refine ⟨fun hnu => ?_, ?_⟩
            · rw [hsnoc, hcnt (NoUb.of_append hnu).1]
              simp [ThreadD.tmemOps, h32]
            · simp [ThreadD.TmemWarp, h32]
  · have hne : isTmemOp e = false := by
      by_contra h
      exact hat' (tmem_site hat hc hf (by simpa using h))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsnoc
    rcases d with p | (l | m | s | c)
    · have h := Prologue.next_tmem rfl hn (by simpa [ThreadD.AtTmem] using hat') hw
      exact ⟨fun hnu => by rw [hsnoc, hcnt (NoUb.of_append hnu).1, h.1], h.2⟩
    · obtain ⟨l', -, rfl⟩ := next_of_loader hn
      exact ⟨fun hnu => by rw [hsnoc, hcnt (NoUb.of_append hnu).1]; rfl, trivial⟩
    · obtain ⟨m', -, rfl⟩ := next_of_mma hn
      exact ⟨fun hnu => by rw [hsnoc, hcnt (NoUb.of_append hnu).1]; rfl, trivial⟩
    · obtain ⟨s', -, rfl⟩ := next_of_sched hn
      exact ⟨fun hnu => by rw [hsnoc, hcnt (NoUb.of_append hnu).1]; rfl, trivial⟩
    · obtain ⟨c', hn', rfl⟩ := next_of_cons hn
      have hs : c.site ≠ .relinquish ∧ c.site ≠ .dealloc := by
        simp only [ThreadD.AtTmem, not_or] at hat'
        exact hat'
      have h := Consumer.next_tmem rfl hn' hs.1 hs.2 hw
      exact ⟨fun hnu => by rw [hsnoc, hcnt (NoUb.of_append hnu).1, h.1], h.2⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## RoleActors -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
private theorem fires_elect_mask {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {pc : Nat} {e : Event} {o : Option TState}
    {bits : BitVec 64} {ty : Option DType} (hm : readBits L g t 32 mask = .ok bits)
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e o) :
    (∃ inst leader, e = ⟨pc, .elect bits.toNat inst leader⟩) ∨ ∃ f, e = ⟨pc, .ub f⟩ := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm] at hf
  split_ifs at hf
  · obtain ⟨inst, leader, rfl, -⟩ := hf
    exact .inl ⟨inst, leader, rfl⟩
  · exact .inr ⟨_, hf.1⟩

/-- Among the events `es`, a full-mask election at `pc` elected thread `g`'s lane. -/
@[expose]
def ElectedIn (L : Launch) (g pc : Nat) (es : List Event) : Prop :=
  ∃ (j inst leader : Nat), es[j]? = some (⟨pc, .elect 4294967295 inst leader⟩ : Event) ∧
    laneOf L g = leader

theorem ElectedIn.snoc {L : Launch} {g pc : Nat} {es : List Event} (e : Event)
    (h : ElectedIn L g pc es) : ElectedIn L g pc (es ++ [e]) := by
  obtain ⟨j, inst, leader, hj, hl⟩ := h
  exact ⟨j, inst, leader, by rw [List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp hj).1]; exact hj, hl⟩

theorem ElectedIn.last {L : Launch} {g pc : Nat} {es : List Event} {inst leader : Nat}
    (hl : laneOf L g = leader) :
    ElectedIn L g pc (es ++ [(⟨pc, .elect 4294967295 inst leader⟩ : Event)]) :=
  ⟨es.length, inst, leader, by simp, hl⟩

/-- The scheduler's exit sites. -/
@[expose]
def Scheduler.Site.done : Scheduler.Site → Bool
  | .exitArrive | .exitWait | .exit => true
  | _ => false

/-- A role state past its election and before its exit. -/
@[expose]
def Prologue.Role.engaged : Prologue.Role → Bool
  | .loader l => !l.site.done
  | .mma m => decide (m.site ≠ .elect) && !m.site.done
  | .sched s => decide (s.site ≠ .elect) && !s.site.done
  | .cons _ => false

/-- The prologue enters the loader's loop only at the role election, on the elected lane. -/
theorem Prologue.next_loaderLoop {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {l : Loader.D}
    (hn : Prologue.next L g p e = some (some (.inr (.loader l)))) (hd : l.site.done = false) :
    p.site = .roleElect ∧ ∃ mk inst leader, e.kind = .elect mk inst leader ∧ laneOf L g = leader :=
      by
  obtain ⟨s, w⟩ := p
  obtain ⟨pc, k⟩ := e
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.loader.injEq] at hn)
  all_goals (try subst hn)
  all_goals first
    | (simp [Prologue.loaderIdle, Loader.Site.done] at hd; done)
    | simp_all

/-- An engaged role state follows the election of its lane. -/
@[expose]
def ActorInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inr r, es => r.engaged = true → ∀ pc, r.electPc = some pc → ElectedIn L g pc es
  | _, _ => True

theorem Loader.done_next {L : Launch} {g : Nat} {l l' : Loader.D} {e : Event}
    (hd : l.site.done = true) (hn : Loader.next L g l e = some (some l')) : l'.site.done = true :=
      by
  obtain ⟨s, m, n, q, cp, r, x⟩ := l
  cases s <;> simp [Loader.Site.done] at hd <;> simp only [Loader.next] at hn <;>
    simp_all [Loader.Site.done] <;> (obtain rfl := hn; rfl)

/-- Off the election, a role step keeps an engaged state's election. -/
private theorem actor_keep {L : Launch} {g : Nat} {pre : List Event} {e : Event}
    {r r' : Prologue.Role} (hq : ActorInv L g (.inr r) pre) (hpc : r'.electPc = r.electPc)
    (hk : r'.engaged = true → r.engaged = true) : ActorInv L g (.inr r') (pre ++ [e]) :=
  fun he pc' hp => (hq (hk he) pc' (hpc ▸ hp)).snoc e

theorem actorInv {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      ActorInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (ActorInv L g) trivial ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · -- the prologue enters a role
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · trivial
    · intro hd pc hpc
      simp only [Prologue.Role.engaged, Bool.not_eq_true'] at hd
      simp only [Prologue.Role.electPc, Option.some.injEq] at hpc
      subst hpc
      obtain ⟨hrole, -, -, -, -, -⟩ := Prologue.next_loaderLoop hn hd
      obtain ⟨s, w⟩ := p
      simp only at hrole
      subst hrole
      obtain ⟨inst, leader, rfl, -⟩ := Prologue.event_roleElect rfl hat hc hf
      obtain ⟨-, mk, inst', leader', hk, hl⟩ := Prologue.next_loaderLoop hn hd
      simp only [Kind.elect.injEq] at hk
      obtain ⟨-, -, rfl⟩ := hk
      exact ElectedIn.last hl
    · intro hd
      rcases Prologue.next_mma hn with h | h <;>
        simp [Prologue.Role.engaged, h, Mma.Site.done] at hd
    · intro hd
      rw [Prologue.next_sched hn] at hd
      simp [Prologue.Role.engaged, Prologue.schedStart] at hd
    · intro hd
      simp [Prologue.Role.engaged] at hd
  · -- the loader
    obtain ⟨l', hl, rfl⟩ := next_of_loader hn
    refine actor_keep hq rfl fun hd => ?_
    simp only [Prologue.Role.engaged, Bool.not_eq_true'] at hd ⊢
    cases hdl : l.site.done
    · rfl
    · rw [Loader.done_next hdl hl] at hd
      cases hd
  · -- the MMA warps
    obtain ⟨m', hm, rfl⟩ := next_of_mma hn
    by_cases he : m.site = .elect
    · intro hd pc hpc
      simp only [Prologue.Role.electPc, Option.some.injEq] at hpc
      subst hpc
      obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := m
      simp only at he
      subst he
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_elect_3)
      have hmask : readBits L g t 32 (.reg 836) = .ok (BitVec.ofNat 64 4294967295) :=
        readBits_b32 hat.2.2.2.2.2.2 (by decide)
      rcases fires_elect_mask hmask hf with ⟨inst, leader, rfl⟩ | ⟨f, rfl⟩
      · simp only [Mma.next] at hm
        split_ifs at hm with hl
        · exact ElectedIn.last hl
        · obtain rfl := Option.some.inj (Option.some.inj hm)
          simp [Prologue.Role.engaged, Mma.Site.done] at hd
      · simp [Mma.next] at hm
    · refine actor_keep hq rfl fun hd => ?_
      simp only [Prologue.Role.engaged, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hd ⊢
      refine ⟨he, ?_⟩
      cases hdm : m.site.done
      · rfl
      · obtain ⟨s, w, q, fp, ap, cp, r, x⟩ := m
        cases s <;> simp [Mma.Site.done] at hdm <;> simp only [Mma.next] at hm <;>
          first | (obtain rfl := Option.some.inj (Option.some.inj hm); simp [Mma.Site.done] at hd) |
            cases hm
  · -- the scheduler
    obtain ⟨s', hs, rfl⟩ := next_of_sched hn
    by_cases he : sd.site = .elect
    · intro hd pc hpc
      simp only [Prologue.Role.electPc, Option.some.injEq] at hpc
      subst hpc
      obtain ⟨s, ap, cp, r, x⟩ := sd
      simp only at he
      subst he
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_elect_2)
      have hmask : readBits L g t 32 (.reg 630) = .ok (BitVec.ofNat 64 4294967295) :=
        readBits_b32 hat.2.2.2.2.2.1 (by decide)
      rcases fires_elect_mask hmask hf with ⟨inst, leader, rfl⟩ | ⟨f, rfl⟩
      · simp only [Scheduler.next] at hs
        split_ifs at hs with hl
        · exact ElectedIn.last hl
        · obtain rfl := Option.some.inj (Option.some.inj hs)
          simp [Prologue.Role.engaged, Scheduler.Site.done] at hd
      · simp [Scheduler.next] at hs
    · refine actor_keep hq rfl fun hd => ?_
      simp only [Prologue.Role.engaged, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hd ⊢
      refine ⟨he, ?_⟩
      cases hdm : sd.site.done
      · rfl
      · obtain ⟨s, ap, cp, r, x⟩ := sd
        cases s <;> simp [Scheduler.Site.done] at hdm <;> simp only [Scheduler.next] at hs <;>
          first | (obtain rfl := Option.some.inj (Option.some.inj hs);
                    simp [Scheduler.Site.done] at hd) | cases hs
  · obtain ⟨c', -, rfl⟩ := next_of_cons hn
    intro hd
    simp [Prologue.Role.engaged] at hd

/-- An mbarrier event of an elected role follows the election of its lane. -/
theorem role_elected {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {r : Prologue.Role}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr r)))
    {pc : Nat} (hpc : r.electPc = some pc) (hk : ObjectKind e.kind) :
    ∃ j inst leader, j < k ∧ X.get (g, j) = some ⟨pc, .elect 4294967295 inst leader⟩ ∧
      laneOf L g = leader := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX he hσ
    (.inl rfl)
  have hop : objectOp ins.op = true := by
    cases h : objectOp ins.op
    · exact absurd hk (notObject_of_op h hfire)
    · rfl
  have hen : r.engaged = true := by
    rcases r with ⟨s, _, _, _, _, _, _⟩ | ⟨s, _, _, _, _, _, _, _⟩ | ⟨s, _, _, _, _⟩ | c
    · cases s
      case exitArrive =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
        cases hop
      case exitWait =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
        cases hop
      case exit =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
        cases hop
      all_goals rfl
    · cases s
      case elect =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_elect_3)
        cases hop
      case exitArrive =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
        cases hop
      case exitWait =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
        cases hop
      case exit =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
        cases hop
      all_goals rfl
    · cases s
      case elect =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_elect_2)
        cases hop
      case exitArrive =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
        cases hop
      case exitWait =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
        cases hop
      case exit =>
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
        cases hop
      all_goals rfl
    · simp [Prologue.Role.electPc] at hpc
  obtain ⟨j, inst, leader, hj, hl⟩ := actorInv hpre hg htr k _ hσ hen pc hpc
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  refine ⟨j, inst, leader, hjk, ?_, hl⟩
  change (X.tr g)[j]? = _
  rw [← List.getElem?_take_of_lt hjk]
  exact hj
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## Warp -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Prologue
/-- The warp index of thread `g`. -/
abbrev warpOf (L : Launch) (g : Nat) : Nat := g % L.block / 32

theorem warpOf_lt {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) (g : Nat) :
    warpOf L g < 12 := by
  unfold warpOf
  rw [hpre.block]
  omega

/-- The shuffle event: lane 0's operand is the thread's warp index. -/
theorem shfl_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.shfl, 0⟩ t) (hc : kernel.code[Site.shfl.pc]? = some ins)
    (hf : Fires Site.shfl.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ recv ok, e = ⟨Site.shfl.pc, .shfl .idx (PTX.V5.Core.b32 (warpOf L g)) 0 31 recv ok⟩ := by
  obtain ⟨recv, ok, he, -⟩ := event_shfl hpre rfl h hc hf
  exact ⟨recv, ok, he⟩

/-- The first event of thread `g`, fired from the machine's initial state, is the shuffle. -/
theorem first_fired {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {e : Event} {o : Option TState}
    (hf : (code L g).toMachine.Fired (some (code L g).init) e o) :
    ∃ recv ok, e = ⟨Site.shfl.pc, .shfl .idx (PTX.V5.Core.b32 (warpOf L g)) 0 31 recv ok⟩ := by
  obtain ⟨t, ins, hat, -, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
  exact shfl_event hpre hat hc hfire
end Prologue

/-- In an execution every thread's shuffle returns its warp index. -/
theorem first_event {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat} (hg : g < L.threads)
    {e : Event} (he : X.get (g, 0) = some e) :
    e = ⟨Prologue.Site.shfl.pc, .shfl .idx (PTX.V5.Core.b32 (Prologue.warpOf L g)) 0 31
      (PTX.V5.Core.b32 (Prologue.warpOf L g)) true⟩ := by
  have hfirst : ∀ h < L.threads, ∀ ev, X.get (h, 0) = some ev →
      ∃ recv ok, ev = ⟨Prologue.Site.shfl.pc,
        .shfl .idx (PTX.V5.Core.b32 (Prologue.warpOf L h)) 0 31 recv ok⟩ := by
    intro h hh ev hev
    obtain ⟨o, hf⟩ := (V5.Frame.trace (fun _ => sound hpre) hX hh).fired_at hev
      (τ := some (code L h).init) rfl
    exact Prologue.first_fired hpre hh hf
  obtain ⟨recv, ok, rfl⟩ := hfirst g hg e he
  obtain ⟨rfl, rfl⟩ := first_shfl_value hX (by rw [hpre.block]; decide) hfirst
    (fun g h hw => by simp only [Prologue.warpOf, hw.2]) hg he
  rfl
end
end PTX.Kernels.Fp16Gemm8192.Proof
