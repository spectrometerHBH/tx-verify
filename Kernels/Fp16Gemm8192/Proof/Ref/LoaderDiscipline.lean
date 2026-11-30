-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderEvents
import Lemmas.V5.NotEvent

public section

/-! # The loader's polls of the empty barriers

A loader thread polls slot `s`'s empty barrier in its CTA twice per trip (blocks `s` and
`s + 4`) and once in the drain. Along its run, the number of its successful polls on that
barrier, modulo 2, is a function of its abstract state (`polled`); so every poll is made
with the parity `(successful polls so far + 1) % 2`. -/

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
