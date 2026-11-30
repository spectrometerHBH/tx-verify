-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
public import Mathlib.Tactic.DeriveFintype
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0

public section

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

namespace Loader

/-- A loader arrives on a full barrier only on its cluster's leader CTA. -/
@[expose]
def ArriveLead (L : Launch) (g : Nat) (d : D) : Prop := ∀ b, d.site = .arrive b → leader L g = true

theorem next_arriveLead {L : Launch} {g : Nat} {d d' : D} {e : Event} (hal : ArriveLead L g d)
    (hn : next L g d e = some (some d')) : ArriveLead L g d' := by
  intro b hb
  obtain ⟨s, m, n, q, cp, r, x⟩ := d
  unfold next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (unfold endOfTrip at hn; split_ifs at hn))
  all_goals (try subst hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals simp_all

end Loader

namespace Mma

/-- The MMA thread resets its K block before releasing the response and keeps it until the
first full poll. -/
@[expose]
def QReset (d : D) : Prop := (d.site = .ack ∨ d.site = .accWait) → d.q = 0

theorem next_qReset {L : Launch} {g : Nat} {d d' : D} {e : Event} (hq : QReset d)
    (hn : next L g d e = some (some d')) : QReset d' := by
  unfold QReset at hq ⊢
  intro hs'
  unfold next at hn
  split at hn
  all_goals try (simp only [Option.some.injEq, reduceCtorEq] at hn; done)
  all_goals (repeat' (first | split_ifs at hn | split at hn))
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (unfold endOfTrip at hn; split_ifs at hn))
  all_goals (try subst hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals simp_all

theorem next_lead {L : Launch} {g : Nat} {d d' : D} {e : Event} (hl : Lead L g d)
    (hn : next L g d e = some (some d')) : Lead L g d' := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  rcases hl with h | h | h | h
  · simp only at h
    subst h
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact .inr (.inl rfl)
  · simp only at h
    subst h
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact .inr (.inr (.inl rfl))
  · simp only at h
    subst h
    simp [next] at hn
  · exact .inr (.inr (.inr h))

end Mma

namespace Scheduler

/-- The scheduler's acknowledgement poll and cancellation request run on its cluster's leader
CTA only (`loopHead`). -/
@[expose]
def Lead (L : Launch) (g : Nat) (d : D) : Prop :=
  d.site = .ackWait ∨ d.site = .tryCancel → Loader.leader L g = true

theorem next_lead {L : Launch} {g : Nat} {d d' : D} {e : Event} (hl : Lead L g d)
    (hn : next L g d e = some (some d')) : Lead L g d' := by
  intro hs
  obtain ⟨site, ap, cp, r, x⟩ := d
  cases site
  all_goals simp only [next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals (try subst hn)
  all_goals (try simp only [loopHead] at hs)
  all_goals (try split at hs)
  all_goals simp_all [Lead]

end Scheduler

/-- Only a group's first consumer thread acknowledges the CLC response (`Consumer.next` at
`.clcBar`). -/
@[expose]
def Consumer.AckFirst (L : Launch) (g : Nat) (d : Consumer.D) : Prop :=
  d.site = .ack → Consumer.first L g = true

deriving instance Fintype for Prologue.Site
deriving instance Fintype for Loader.Site
deriving instance Fintype for Mma.Site
deriving instance Fintype for Consumer.Site

/-- Whether the instruction at `pc` is one kind `k` accepts. -/
def siteOk (k : NextKind) (pc : Nat) : Bool :=
  (kernel.code[pc]?).any fun ins => kindOp k ins.op

theorem prologue_sites : ∀ s : Prologue.Site, siteOk (prologueKind s) (Ref.refPcs.proPc s) = true :=
    by
  decide +kernel

theorem loader_sites : ∀ s : Loader.Site, siteOk (loaderKind s) (Ref.refPcs.loaderPc s) = true := by
  decide +kernel

theorem mma_sites : ∀ s : Mma.Site, siteOk (mmaKind s) (Ref.refPcs.mmaPc s) = true := by
  decide +kernel

theorem sched_sites (s : Scheduler.Site) :
    siteOk (schedKind s) (Ref.refPcs.schedPc s) = true := by
  cases s <;> decide +kernel

theorem cons_sites : ∀ s : Consumer.Site, siteOk (consKind s) (Ref.refPcs.consPc s) = true := by
  decide +kernel

theorem prologue_alloc : ∀ s : Prologue.Site, (kernel.code[Ref.refPcs.proPc s]?).all
    (fun ins => !allocOp ins.op || decide (s = .alloc) || decide (s = .allocWrite)) = true := by
  decide +kernel

theorem loader_no_alloc : ∀ s : Loader.Site,
    (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !allocOp ins.op) = true := by
  decide +kernel

theorem mma_no_alloc : ∀ s : Mma.Site,
    (kernel.code[Ref.refPcs.mmaPc s]?).all (fun ins => !allocOp ins.op) = true := by
  decide +kernel

theorem sched_no_alloc (s : Scheduler.Site) :
    (kernel.code[Ref.refPcs.schedPc s]?).all (fun ins => !allocOp ins.op) = true := by
  cases s <;> decide +kernel

theorem cons_no_alloc : ∀ s : Consumer.Site,
    (kernel.code[Ref.refPcs.consPc s]?).all (fun ins => !allocOp ins.op) = true := by
  decide +kernel



theorem ref_site_kindOp (d : ThreadD) {ins : Instr}
    (hc : kernel.code[Ref.refPcs.threadPc d]? = some ins) :
    kindOp (nextKind d) ins.op = true := by
  have h : siteOk (nextKind d) (Ref.refPcs.threadPc d) = true := by
    rcases d with p | (l | m | s | c)
    · exact prologue_sites p.site
    · exact loader_sites l.site
    · exact mma_sites m.site
    · exact sched_sites s.site
    · exact cons_sites c.site
  simpa [siteOk, hc] using h

theorem ref_alloc_site {d : ThreadD} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.threadPc d]? = some ins) (ha : allocOp ins.op = true) :
    ∃ p : Prologue.D, d = .inl p ∧ (p.site = .alloc ∨ p.site = .allocWrite) := by
  rcases d with p | (l | m | s | c)
  · have h := prologue_alloc p.site
    change (kernel.code[Ref.refPcs.proPc p.site]?).all _ = true at h
    change kernel.code[Ref.refPcs.proPc p.site]? = some ins at hc
    simp only [hc, Option.all_some, ha, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact ⟨p, rfl, h⟩
  all_goals exfalso
  · have h := loader_no_alloc l.site
    change kernel.code[Ref.refPcs.loaderPc l.site]? = some ins at hc
    simp [hc, ha] at h
  · have h := mma_no_alloc m.site
    change kernel.code[Ref.refPcs.mmaPc m.site]? = some ins at hc
    simp [hc, ha] at h
  · have h := sched_no_alloc s.site
    change kernel.code[Ref.refPcs.schedPc s.site]? = some ins at hc
    simp [hc, ha] at h
  · have h := cons_no_alloc c.site
    change kernel.code[Ref.refPcs.consPc c.site]? = some ins at hc
    simp [hc, ha] at h

theorem ref_allocWrite_no_wr {L : Launch} {g : Nat} {p : Prologue.D} {t : TState}
    {a : Acc} {bs : List Byte} {u : TState}
    (hs : p.site = .allocWrite)
    (hat : Prologue.AtD L g p t) :
    out kernel Prod L g t ≠ .ev (.write a bs u) := by
  intro hout
  have hpc : t.pc = Cert.Shard0.pc_tc_0 := by
    rw [Prologue.atD_pc hat, hs]; rfl
  have hsub : t.sub ≠ 0 := by
    have hsub' := Prologue.atD_sub hat
    simp [Prologue.sub, hs] at hsub'
    omega
  have hc : kernel.code[t.pc]? = some Cert.Shard0.instr_tc_0 := by
    rw [hpc]; exact Cert.Shard0.code_tc_0
  rw [PTX.Proof.out_event (Prologue.atD_fault hat) hc rfl rfl] at hout
  simp only [Cert.Shard0.instr_tc_0, eventTmpl, tcTmpl, hsub, ↓reduceIte] at hout
  split_ifs at hout <;>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ofExec] at hout
  · cases h1 : effAddr L g t Space.shared 90 0 <;> simp only [h1] at hout
    · cases hout
    · cases h2 : readBits L g t 32 (Opnd.reg 91) <;> simp only [h2] at hout
      · cases hout
      · split_ifs at hout <;> cases hout
  · cases hout

@[expose]
def refAtD (L : Launch) (g : Nat) : ThreadD → TState → Prop
  | .inl p, t => Prologue.AtD L g p t
  | .inr (.loader l), t => Loader.AtD L g l t
  | .inr (.mma m), t => Mma.AtD L g m t
  | .inr (.sched s), t => Scheduler.AtD L g s t
  | .inr (.cons c), t => Consumer.AtD L g c t

theorem refAtD_pc {L : Launch} {g : Nat} {d : ThreadD} {t : TState} (h : refAtD L g d t) :
    t.pc = Ref.refPcs.threadPc d := by
  rcases d with p | (l | m | s | c)
  · exact Prologue.atD_pc h
  · exact Loader.atD_pc h
  · exact Mma.atD_pc h
  · exact Scheduler.atD_pc h
  · exact Consumer.atD_pc h

theorem refAtD_sub {L : Launch} {g : Nat} {d : ThreadD} {t : TState} :
    refAtD L g d t → t.sub = match d with
      | .inl p => Prologue.sub p | .inr (.cons c) => c.site.sub | .inr _ => 0 := by
  intro h
  rcases d with p | (l | m | s | c)
  · exact Prologue.atD_sub h
  · exact Loader.atD_sub h
  · exact Mma.atD_sub h
  · exact Scheduler.atD_sub h
  · exact Consumer.atD_sub h

theorem refAtD_acc {L : Launch} {g : Nat} {d : ThreadD} {t : TState} (h : refAtD L g d t) :
    t.acc = [] := by
  rcases d with p | (l | m | s | c)
  · exact Prologue.atD_acc h
  · exact Loader.atD_acc h
  · exact Mma.atD_acc h
  · exact Scheduler.atD_acc h
  · exact Consumer.atD_acc h

theorem refAtD_fault {L : Launch} {g : Nat} {d : ThreadD} {t : TState} (h : refAtD L g d t) :
    t.fault = none := by
  rcases d with p | (l | m | s | c)
  · exact Prologue.atD_fault h
  · exact Loader.atD_fault h
  · exact Mma.atD_fault h
  · exact Scheduler.atD_fault h
  · exact Consumer.atD_fault h

@[expose]
def refInv (L : Launch) (g : Nat) : ThreadD → Prop
  | .inl p => Prologue.Inv p
  | .inr (.loader l) => Loader.Inv l ∧ Loader.ArriveLead L g l
  | .inr (.mma m) => Mma.Inv m ∧ Mma.QReset m ∧ Mma.Lead L g m
  | .inr (.sched s) => Scheduler.Inv s ∧ Scheduler.Lead L g s
  | .inr (.cons c) => Consumer.Inv c ∧ Consumer.tidOf L g < 256 ∧ Consumer.AckFirst L g c

instance refCodeParams : CodeParams where
  pcs := Ref.refPcs
  chunkOk := Consumer.chunkOk
  atD := refAtD
  atD_pc := refAtD_pc
  atD_sub := refAtD_sub
  atD_acc := refAtD_acc
  atD_fault := refAtD_fault
  inv := refInv
  site_kindOp := ref_site_kindOp
  alloc_site := ref_alloc_site
  allocWrite_no_wr := fun hs hat => ref_allocWrite_no_wr hs hat
  inv_loader := fun h => h.1
  inv_mma := fun h => h.1
  inv_sched_lead := fun h => h.2

theorem Consumer.next_ackFirst {L : Launch} {g : Nat} {d d' : Consumer.D} {e : Event}
    (hn : Consumer.next L g d e = some (some d')) : Consumer.AckFirst L g d' := by
  intro hs
  obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  all_goals simp only [Consumer.next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn; obtain ⟨_, -, rfl⟩ :=
    hn))
  all_goals (try subst hn)
  all_goals simp_all

/-- The prologue enters the scheduler at its start. -/
theorem Prologue.next_sched {L : Launch} {g : Nat} {p : Prologue.D} {e : Event}
    {sd : Scheduler.D} (hn : Prologue.next L g p e = some (some (.inr (.sched sd)))) :
    sd = Prologue.schedStart := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.sched.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [Prologue.schedStart]

/-- The prologue enters the consumers at their start. -/
theorem Prologue.next_cons {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {c : Consumer.D}
    (hn : Prologue.next L g p e = some (some (.inr (.cons c)))) : c = Prologue.consStart := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.cons.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [Prologue.consStart]

end
end PTX.Kernels.Fp16Gemm8192.Proof
