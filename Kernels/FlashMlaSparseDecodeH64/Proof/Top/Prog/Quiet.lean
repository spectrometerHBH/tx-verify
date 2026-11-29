-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Quiet.Progress.Released
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Prog.Classes
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.WfStep
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
public import Lemmas.Quiet.Progress.Other
public import Lemmas.Kernel.Progress.Issue
public import Lemmas.Kernel.Progress.TcSt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CollKey
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CollPcs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Core.Data.TmemPairTypes
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Next
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Prog.Core
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaLayout
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TmemWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticStrong
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaFoot
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Writers
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Followed
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Quiet
import Lemmas.Quiet.Progress.Drained
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.QuietWait
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Bar0
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.ObjNe
import Lemmas.Flow.NotBulk
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.CollRel
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar.Group
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Safe.Base
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Tmem
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.AllocSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Tmem
import Lemmas.Tmem.Alloc512
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.VoteRel
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.NextAll

public section
-- Merged from NextEnv.lean
/-! # The execution facts of a released lane's step (`Descent.NextEnvQ`)

The quiet rows (`NextRow.Quiet`, `Common/Export/Next.lean`) step a released lane by
`Descent.released_stepsUQ`, whose execution facts are `Descent.NextEnvQ`. In a maximal execution
of a safe launch the static and safety ones hold (`Prog.nextEnv`): no undefined behaviour
(`Sched.safe_noUb`), the quiet extension keeps the assumptions (`wfQuiet_all`), synchronization
is guarded (`Prog.guarded`), no releasing store, atomic or thread fence (`Lib/Guarded.lean`), the
MMAs' layouts are injective (`mmaLayoutInjective`, `cta_group::1`), every Tensor Memory word is
4 bytes wide (`tmem_words`: the MMAs are `kind::f16` with an f32 accumulator by their
instruction descriptor words, `Prog.mmaKind`), and the read bytes' conflicting accesses are
ordered (`ReadsOrdered.of_safe`: no race, no mixed-size conflict, and no strong operation,
`strongOrdered`), and a new weak read keeps the assumptions (`wf_snoc_read`: the read-only
constraint is about the `ld.global.nc` reads only). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every MMA is `kind::f16` with bf16 inputs and an f32 accumulator**: the MMA warp's QK and
PV instruction descriptor words (`TmemRow.MmaTc`) decode to `qkD` and `pvD`. -/
theorem Prog.mmaKind (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32 := by
  rintro ⟨g, k⟩ d s acc mask ⟨pc, he⟩
  have hR := tmem_rows hp hX (follow_of hp X hX)
  rcases TmRace.tc_role hR (Frame.lt_of_get hX he) he rfl with ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, _, _, h⟩
  · simp [TmemRow.Wg0Tc] at h
  · rcases h with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨s', _, -, -, h, -, hd, -⟩ |
      ⟨s', _, _, -, -, h, -, -, hd, -⟩ <;>
      simp only [Kind.tc.injEq, reduceCtorEq, TcKind.mma.injEq] at h
    · obtain ⟨-, rfl, -, -⟩ := h
      rw [MmaFoot.qkD_eq hd]
      rfl
    · obtain ⟨-, rfl, -, -⟩ := h
      rw [MmaFoot.pvD_eq hd]
      rfl
  · cases h

/-- The read bytes' conflicting accesses are ordered in a maximal execution of a safe launch. -/
theorem Prog.readsOrdered (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) : ReadsOrdered L X :=
  have hu := hs.2 X hmax.1
  ReadsOrdered.of_safe (fun h => hu (.inr (.inr (.inr (.inl h)))))
    (fun h => hu (.inr (.inr (.inl h)))) (strongOrdered hmax.1)

/-- **The execution facts of a released lane's step**, from safety. -/
theorem Prog.nextEnv (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    {X : Execution} (hmax : Maximal L kernel Assumptions.all m X) :
    Descent.NextEnvQ L kernel Assumptions.all m X where
  max := hmax
  noUb := Sched.safe_noUb (hs.2 X hmax.1)
  wf := wfQuiet_all
  readWf _ _ _ _ _ _ := wf_snoc_read hmax.1
  reads := Prog.readsOrdered hs hmax
  guard := Prog.guarded hs hmax.1
  no_release _ _ _ _ h := noReleasingStore hmax.1 h
  no_release_rmw _ _ _ _ _ h := (noAtomicEvent hmax.1 h).elim
  no_fence _ _ _ := noThreadFence hmax.1
  layout := mmaLayoutInjective hmax.1
  words := tmem_words hmax.1 (Prog.mmaKind hp hmax.1)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Quiet.lean
/-! # The quiet rows: a released lane at an ordinary instruction steps

In a maximal execution of a safe launch every lane has drained its selected tensor stores
(`Prog.drained`: `Maximal.drainedQ` with the stores' visible sources, `Prog.storeSources`), and
the execution facts of a released step hold (`Prog.nextEnv`). So a released pending lane whose
next event is at an instruction outside `Descent.NextKind.Rest` steps (`Prog.ordinary`,
`ordinary_steps`): every exit, fence, barrier, initialization, arrival, read, store, copy, MMA,
commit and Tensor Memory load of every role. The final `ret`'s row follows (`Prog.tail`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every lane has drained its selected tensor stores** in a maximal execution of a safe
launch. -/
theorem Prog.drained (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) (g : Nat) : TensorStore.Drained drainSel X g :=
  Maximal.drainedQ wfQuiet_all hmax (Prog.guarded hs hmax.1)
    (Prog.storeSources hpub hmax.1 (follow_of hp X hmax.1) (Sched.safe_noUb (hs.2 X hmax.1)))
    drainSel g

/-- **A released pending lane whose next event is at an instruction outside `Rest` steps.** -/
theorem Prog.ordinary (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : Sched.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → (Descent.opKind ins.op).Rest = false) :
    Sched.Steps (timed P L) m X (.thread g) :=
  ordinary_steps hp (Prog.nextEnv hp hs hmax) (follow_of hp X hmax.1) hpd hrel hn hub hk
    fun _ _ _ => Prog.drained hp hpub hs hmax g

private theorem code3611_exit :
    ∀ ins, kernel.code[3611]? = some ins → (Descent.opKind ins.op).Rest = false := by
  intro ins h
  have : kernel.code[3611]?.map (fun i => (Descent.opKind i.op).Rest) = some false := by
    decide +kernel
  rw [h] at this
  simpa using this

/-- **The final `ret`'s quiet row.** -/
theorem Prog.tail (hp : Pre P L m) (hpub : Prog.StorePub P L m) (X : Execution) :
    NextRow.Quiet P L m X fun _ pc => pc = 3611 :=
  fun hs hmax _ _ hpd hrel hn hub h _ =>
    Prog.ordinary hp hpub hs hmax hpd hrel hn hub (h ▸ code3611_exit)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietRows.lean
/-! # The quiet rows of the roles

A released pending lane whose next event is at an instruction that needs no partner steps
(`Prog.quietIns`): an instruction outside `Rest` (`Prog.ordinary`), a non-coherent load, a
`tcgen05` fence, copy or shift, a Tensor Memory store or store wait (`other_steps`), or the
register request (`reg_quiet_steps`). A role's quiet row is then a static check of its code (every
pc holds such an instruction or a wait) and, at a wait that cannot fail, the polled object's final
state (`objects_final`: the lane is past barrier 0, `bar0_next`).

Proved: warpgroup 2's row (`Prog.dequantRow`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

/-- The instructions a released lane performs without a partner. -/
@[expose]
def quietOp (op : Op) : Bool :=
  !(Descent.opKind op).Rest || Descent.otherOp op || Sched.tcStoreOp op || Sched.regOp op

/-- `quietOp`, or an instruction at which no next event without undefined behaviour is: a local
instruction or `trap`. -/
@[expose]
def quietOk (op : Op) : Bool :=
  quietOp op || op.isLocal || match op with | .trap => true | _ => false

/-- **A released pending lane at an instruction of `quietOk` steps.** -/
theorem Prog.quietIns (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : Sched.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true) :
    Sched.Steps (timed P L) m X (.thread g) := by
  have hc := Prog.nextEnv hp hs hmax
  have hFw := follow_of hp X hmax.1
  obtain ⟨ins, hins, hloc⟩ := next_site hp hFw hn hub
  have hone : ∀ {Q : Instr → Prop}, Q ins → ∀ ins', kernel.code[e.pc]? = some ins' → Q ins' :=
    fun hq ins' h' => by
      rw [hins] at h'
      cases h'
      exact hq
  have htrap : ∀ {gd}, ins ≠ ⟨gd, .trap⟩ := by
    rintro gd rfl
    obtain ⟨Y, hY, -, he⟩ := hn
    rcases get_source hY he with ⟨f, hf⟩ | ⟨t, ins', o, -, hc', hfire⟩
    · exact hub f hf
    rw [hins] at hc'
    cases hc'
    obtain ⟨he', -⟩ := hfire
    exact hub _ (by rw [he'])
  have h := hk ins hins
  have hq : quietOp ins.op = true := by
    obtain ⟨gd, op⟩ := ins
    cases op <;> simp_all [quietOk]
  simp only [quietOp, Bool.or_eq_true, Bool.not_eq_true'] at hq
  rcases hq with ((h | h) | h) | h
  · exact Prog.ordinary hp hpub hs hmax hpd hrel hn hub (hone (Q := fun i => _ = _) h)
  · exact other_steps hp hc hFw hpd hrel hn hub
      (hone (Q := fun i => _ = _) (by simp [h]))
  · exact other_steps hp hc hFw hpd hrel hn hub
      (hone (Q := fun i => _ = _) (by simp [h]))
  · exact reg_quiet_steps hp hc hFw hpd hrel hn hub (hone (Q := fun i => _ = _) h)

/-- **The polled object of a lane past pc 97 has a final state**, for a family of its CTA. -/
theorem Prog.objFinal (hIn : Top.Inputs P L m) (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hrel : Step.Released L X g) (hn : Sched.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : 97 < e.pc) (hg : g < L.threads) (f : MbarFam) :
    ∃ st, MBarrier.stateBefore (X.objects (MbarRow.loc L g f))
      (X.objects (MbarRow.loc L g f)).length = some st := by
  have hFw := follow_of hp X hX
  have hb := bar0_next hp hFw hn hub hpc
  rw [← List.take_length (l := X.tr g)] at hb
  exact objects_final hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) hg (.inr ⟨rfl, hrel⟩) hb f

private theorem deq_code_all : (((kernel.code.drop 2606).take 1005).zipIdx).all
    (fun p => p.2 + 2606 == 2644 || p.2 + 2606 == 2677 || p.2 + 2606 == 2684 ||
      quietOk p.1.op) = true := by
  decide +kernel

/-- Warpgroup 2's code: every pc holds a quiet instruction or one of its three waits. -/
private theorem deq_code : ∀ pc, 2606 ≤ pc → pc < 2606 + 1005 → ∀ ins,
    kernel.code[pc]? = some ins → pc = 2644 ∨ pc = 2677 ∨ pc = 2684 ∨ quietOk ins.op = true := by
  intro pc hlo hhi ins hins
  have hm : (ins, pc - 2606) ∈ ((kernel.code.drop 2606).take 1005).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, List.getElem?_drop]
    simpa [show pc - 2606 < 1005 by omega, show 2606 + (pc - 2606) = pc by omega] using hins
  have h := List.all_eq_true.mp deq_code_all _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr h))

private theorem deq_wait : ∀ pc ∈ [2644, 2677, 2684], ∀ ins, kernel.code[pc]? = some ins →
    Sched.waitOp ins.op = true := by
  have : [2644, 2677, 2684].all (fun pc => kernel.code[pc]?.all fun i => Sched.waitOp i.op) =
      true := by decide +kernel
  intro pc hpc ins hins
  have h := List.all_eq_true.mp this pc hpc
  rw [hins] at h
  simpa using h

/-- **Warpgroup 2's quiet row.** -/
theorem Prog.dequantRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.DequantAt L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, -, hlo, hhi⟩ := hat
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := Sched.safe_noUb (hs.2 X hX)
  by_cases hw : e.pc = 2644 ∨ e.pc = 2677 ∨ e.pc = 2684
  · obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins :=
      Option.isSome_iff_exists.mp (by rcases hw with h | h | h <;> rw [h] <;> decide +kernel)
    have hwo := deq_wait e.pc (by rcases hw with h | h | h <;> simp [h]) ins hins
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hlo hhi hw hf hins
    subst hkd
    have hfin := Prog.objFinal hIn hp hX hrel hn hub (by show 97 < pc; omega) hpd.1
    rcases dequant_next hp hFw hn hub ⟨hlo, by show pc ≤ 3610; omega⟩ with
      ⟨-, ok', hk⟩ | ⟨-, b, q', ok', hk⟩ | ⟨-, b, q', ok', hk⟩ | ⟨h3610, -⟩ | ⟨hnw, -⟩
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin .qUtccp)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin _)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin _)
    · simp only at h3610
      omega
    · exact (hnw l q ok true sc rfl).elim
  · refine Prog.quietIns hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    rcases deq_code e.pc hlo (by omega) ins hins with h | h | h | h
    · exact (hw (.inl h)).elim
    · exact (hw (.inr (.inl h))).elim
    · exact (hw (.inr (.inr h))).elim
    · exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietColl.lean
/-! # Quiet instructions and warp collectives

`Prog.quietColl`: a released pending lane whose next event is at an instruction that is quiet
(`quietOk`) or a warp collective with a static part (`CollIns`) steps; the collective's facts are
`coll_rel`, with every barrier's participant group (`bar_group`). `code_scan` turns a static check
of a pc range of the code into a statement about the instruction at each pc. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A check of a pc range of the code**, as a statement about each pc of the range. -/
theorem code_scan {a n : Nat} {F : Nat → Instr → Bool}
    (h : (((kernel.code.drop a).take n).zipIdx).all (fun p => F (p.2 + a) p.1) = true) :
    ∀ pc, a ≤ pc → pc < a + n → ∀ ins, kernel.code[pc]? = some ins → F pc ins = true := by
  intro pc hlo hhi ins hins
  have hm : (ins, pc - a) ∈ ((kernel.code.drop a).take n).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, List.getElem?_drop]
    simpa [show pc - a < n by omega, show a + (pc - a) = pc by omega] using hins
  have := List.all_eq_true.mp h _ hm
  rwa [show pc - a + a = pc by omega] at this

/-- **A check of a pc range**: every pc holds a pc of the list `ps`, a quiet instruction or a warp
collective. -/
theorem Prog.scanOf {a n : Nat} {ps : List Nat}
    (h : (((kernel.code.drop a).take n).zipIdx).all
      (fun p => decide (p.2 + a ∈ ps) || quietOk p.1.op || collInsB p.1) = true) :
    ∀ pc, a ≤ pc → pc < a + n → ∀ ins, kernel.code[pc]? = some ins →
      pc ∈ ps ∨ quietOk ins.op = true ∨ CollIns ins := by
  intro pc hlo hhi ins hins
  have := code_scan (F := fun pc i => decide (pc ∈ ps) || quietOk i.op || collInsB i) h pc hlo hhi
    ins hins
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (by simpa [collInsB, CollIns] using h))

/-- **The pcs of a list hold waits.** -/
theorem Prog.waitPcs {ps : List Nat}
    (h : ps.all (fun pc => kernel.code[pc]?.any fun i => Sched.waitOp i.op) = true) :
    ∀ pc ∈ ps, ∃ ins, kernel.code[pc]? = some ins ∧ Sched.waitOp ins.op = true := by
  intro pc hpc
  have := List.all_eq_true.mp h pc hpc
  cases hc : kernel.code[pc]? with
  | none => simp [hc] at this
  | some ins => simp only [hc, Option.any_some] at this; exact ⟨ins, rfl, this⟩

/-- **A released pending lane at a quiet instruction or a warp collective steps.** -/
theorem Prog.quietColl (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : Sched.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true ∨ CollIns ins) :
    Sched.Steps (timed P L) m X (.thread g) := by
  by_cases hq : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true
  · exact Prog.quietIns hp hpub hs hmax hpd hrel hn hub hq
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := Sched.safe_noUb (hs.2 X hX)
  have hR := hIn.bar hp X hX hFw
  refine coll_quiet_steps hp (Prog.nextEnv hp hs hmax) hs hFw
    (fun h => Prog.drained hp hpub hs hmax h)
    (coll_rel hp hX hFw hnu fun hg he => ?_) hpd hrel hn hub fun ins hins => ?_
  · obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
    exact ⟨q, h1, h2⟩
  · rcases hk ins hins with h | h
    · exact (hq fun ins' h' => by rw [hins] at h'; cases h'; exact h).elim
    · exact h

/-- **A quiet row of a role with waits** (`Wp`: the pcs of its waits). Every pc of the role
(`At`) holds a quiet instruction, a warp collective with a static part, or a wait; a wait that
cannot fail as a next event polls an object of the lane's CTA (`hloc`) with a final state
(`Prog.objFinal`) and steps by the role's `<role>_quietWait` (`hstep`). -/
theorem Prog.rowGen (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) {At : Nat → Nat → Prop} {Wp : Nat → Prop}
    (hscan : ∀ {g pc}, At g pc → ∀ ins, kernel.code[pc]? = some ins →
      Wp pc ∨ quietOk ins.op = true ∨ CollIns ins)
    (hwait : ∀ {pc}, Wp pc → ∃ ins, kernel.code[pc]? = some ins ∧ Sched.waitOp ins.op = true)
    (hloc : ∀ {g pc l q ok sc}, At g pc → Wp pc → Consistent L kernel Assumptions.all m X →
      Follow P L X → Sched.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩ →
      ∃ f, l = MbarRow.loc L g f ∧ 97 < pc)
    (hstep : ∀ {g pc l q ok sc}, At g pc → Wp pc → Follow P L X →
      Maximal L kernel Assumptions.all m X → ¬ HasUb X → Frame.Pending L X g →
      Step.Released L X g → Sched.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩ →
      ¬ FailsAt L m X g pc →
      (∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) →
      Sched.Steps (timed P L) m X (.thread g)) :
    NextRow.Quiet P L m X At := by
  intro hs hmax g e hpd hrel hn hub hat hf
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := Sched.safe_noUb (hs.2 X hX)
  by_cases hw : Wp e.pc
  · obtain ⟨ins, hins, hwo⟩ := hwait hw
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hw hat hf
    subst hkd
    obtain ⟨f, rfl, h97⟩ := hloc hat hw hX hFw hn
    exact hstep hat hw hFw hmax hnu hpd hrel hn hf (Prog.objFinal hIn hp hX hrel hn hub h97 hpd.1 f)
  · refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    rcases hscan hat ins hins with h | h | h
    · exact (hw h).elim
    · exact .inl h
    · exact .inr h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietAlloc.lean
/-! # Every recorded allocation is at column 0

The code's only allocation is the startup's of 512 columns (`tmem_res`), and a 512-column
allocation of a replayable history is at column 0 (`Consistent.alloc512_base`; the history replays
without a fault by `Safe.noTmemResource`). It is the hypothesis of the library's step of a lane at
the allocation (`alloc_quiet_steps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every recorded Tensor Memory allocation is at column 0.** -/
theorem Prog.allocZero (hIn : Top.Inputs P L m) (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    {cta : Nat} {r : Tmem.Pair.Requests} (hr : r ∈ X.tmemHistory cta) (n col : Nat)
    (hact : r.action = .alloc n col) : col = 0 := by
  have hv := ((hX.tmemPair.1 cta).1 r hr).2.2
  have hreq := ((hX.tmemPair.1 cta).1 r hr).2.1
  have hlt := (Tmem.Pair.WarpRequest.event_props hv 0).2.2
  have hl0 := hv.2.2.1 0
  have hreq' : r.own.request = .alloc n := by rw [← hreq, hact]; rfl
  rw [hreq'] at hl0
  have hn : n = 512 := by
    obtain ⟨-, h⟩ := tmem_res (tmem_rows hp hX hFw) hlt hl0 rfl
    rcases h with ⟨-, -, h | h⟩ | ⟨hA, -⟩
    · exact Tmem.Request.alloc.inj h
    · cases h
    · obtain ⟨-, h, -⟩ := wg0_deallocOps hp hX hFw hl0 hA rfl
      cases h
  subst hn
  exact hX.alloc512_base (tmemNoFault_of_safe (Safe.noTmemResource hp hIn hX hFw) cta)
    hr hact

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietIndex.lean
/-! # The index warp's quiet row

Every pc of the index code (2332-2586) holds a quiet instruction, a warp collective with a static
part (the four shuffles 2464, 2467, 2553, 2556), or one of the two waits (2446, 2534), which
cannot fail as a next event and whose polled slot has a final state. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem ix_code_all : (((kernel.code.drop 2332).take 255).zipIdx).all
    (fun p => p.2 + 2332 == 2446 || p.2 + 2332 == 2534 || quietOk p.1.op || collInsB p.1) =
      true := by
  decide +kernel

/-- **The index warp's quiet row.** -/
theorem Prog.indexRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.IndexAt L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, hlo, hhi⟩ := hat
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := Sched.safe_noUb (hs.2 X hX)
  by_cases hw : e.pc = 2446 ∨ e.pc = 2534
  · obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins :=
      Option.isSome_iff_exists.mp (by rcases hw with h | h <;> rw [h] <;> decide +kernel)
    have hwo : Sched.waitOp ins.op = true := by
      have : [2446, 2534].all (fun pc => kernel.code[pc]?.all fun i => Sched.waitOp i.op) =
          true := by decide +kernel
      have h := List.all_eq_true.mp this e.pc (by rcases hw with h | h <;> simp [h])
      rw [hins] at h
      simpa using h
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hlo hhi hw hf hins
    subst hkd
    have hfin := Prog.objFinal hIn hp hX hrel hn hub (by show 97 < pc; omega) hpd.1
    rcases index_next hp hFw hn hub ⟨hlo, hhi⟩ with ⟨-, b, q', ok', hk⟩ | ⟨-, b, q', ok', hk⟩ |
        ⟨h2585, -⟩ | ⟨hnw, -⟩
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact index_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf (hfin _)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact index_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf (hfin _)
    · simp only at h2585
      omega
    · exact (hnw l q ok true sc rfl).elim
  · refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    have h := code_scan (a := 2332) (n := 255) (F := fun pc i =>
      pc == 2446 || pc == 2534 || quietOk i.op || collInsB i) ix_code_all e.pc hlo
      (by omega) ins hins
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact (hw (.inl (by omega))).elim
    · exact (hw (.inr (by omega))).elim
    · exact .inl h
    · exact .inr (by simpa [collInsB, CollIns] using h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietMma.lean
/-! # The MMA warp's quiet row

Every pc of the MMA code (1850-2161) holds a quiet instruction, the election (1853, a warp
collective with the full mask) or one of four waits, which cannot fail as a next event
(`Prog.rowGen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem mma_code_all : (((kernel.code.drop 1850).take 312).zipIdx).all
    (fun p => decide (p.2 + 1850 ∈ [1931, 1983, 2012, 2107]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem mma_wait_ops : [1931, 1983, 2012, 2107].all
    (fun pc => kernel.code[pc]?.any fun i => Sched.waitOp i.op) = true := by
  decide +kernel

/-- **The MMA warp's quiet row.** -/
theorem Prog.mmaRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.MmaAt L) :=
  Prog.rowGen hIn hp hpub X (Wp := (· ∈ [1931, 1983, 2012, 2107]))
    (fun {g pc} hat ins hins => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact Prog.scanOf mma_code_all pc hlo (by omega) ins hins)
    (fun {pc} hw => Prog.waitPcs mma_wait_ops pc hw)
    (fun {g pc l q ok sc} hat hw _ hFw hn => by
      obtain ⟨-, hlo, hhi⟩ := hat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hr : 1853 ≤ pc ∧ pc ≤ 2160 := by omega
      rcases mma_next hp hFw hn (fun f h => by cases h) hr with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk; obtain ⟨rfl, -⟩ := hk; exact ⟨_, rfl, by omega⟩))
    (fun {g pc l q ok sc} hat _ hFw hmax hnu hpd hrel hn hf hfin => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact mma_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietStartup.lean
/-! # The startup's quiet row

Every pc of the startup (below 103) holds a quiet instruction, a warp collective (the shuffles 6
and 9, the elections 16 and 31), or the allocation at pc 91, which steps because every recorded
allocation is at column 0 (`Prog.allocZero`). The startup polls no mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem st_code_all : (((kernel.code.drop 0).take 103).zipIdx).all
    (fun p => decide (p.2 + 0 ∈ [91]) || quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

private theorem st_alloc : kernel.code[91]?.all (fun i => Sched.allocOp i.op) = true := by
  decide +kernel

/-- **The startup's quiet row.** -/
theorem Prog.startupRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X fun _ pc => MbarRow.StartupAt pc := by
  intro hs hmax g e hpd hrel hn hub hat hf
  by_cases h91 : e.pc = 91
  · have hX := hmax.1
    have hFw := follow_of hp X hX
    refine alloc_quiet_steps hp (Prog.nextEnv hp hs hmax) hFw hpd hrel hn hub (fun ins hins => ?_)
      fun hr n col h => Prog.allocZero hIn hp hX hFw hr n col h
    rw [h91] at hins
    simpa [hins] using st_alloc
  · refine Prog.rowGen hIn hp hpub X (At := fun _ pc => MbarRow.StartupAt pc ∧ pc ≠ 91)
      (Wp := (· ∈ ([] : List Nat))) ?_ (fun hw => (List.not_mem_nil hw).elim)
      (fun _ hw => (List.not_mem_nil hw).elim) (fun _ hw => (List.not_mem_nil hw).elim) hs hmax
      hpd hrel hn hub ⟨hat, h91⟩ hf
    intro g pc hat ins hins
    obtain ⟨h103, h91'⟩ := hat
    rcases Prog.scanOf (a := 0) st_code_all pc (Nat.zero_le _)
      (by simp only [MbarRow.StartupAt] at h103; omega) ins hins with h | h | h
    · exact (h91' (by simpa using h)).elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietTma.lean
/-! # The TMA warp's quiet row

Every pc of the TMA code (2162-2331) holds a quiet instruction, the election (2165, a warp
collective with the full mask) or one of four waits, which cannot fail as a next event
(`Prog.rowGen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem tma_code_all : (((kernel.code.drop 2162).take 170).zipIdx).all
    (fun p => decide (p.2 + 2162 ∈ [2205, 2209, 2234, 2245]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem tma_wait_ops : [2205, 2209, 2234, 2245].all
    (fun pc => kernel.code[pc]?.any fun i => Sched.waitOp i.op) = true := by
  decide +kernel

/-- **The TMA warp's quiet row.** -/
theorem Prog.tmaRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.TmaAt L) :=
  Prog.rowGen hIn hp hpub X (Wp := (· ∈ [2205, 2209, 2234, 2245]))
    (fun {g pc} hat ins hins => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact Prog.scanOf tma_code_all pc hlo (by omega) ins hins)
    (fun {pc} hw => Prog.waitPcs tma_wait_ops pc hw)
    (fun {g pc l q ok sc} hat _ _ hFw hn => by
      obtain ⟨-, hlo, hhi⟩ := hat
      rcases tma_next hp hFw hn (fun f h => by cases h) ⟨hlo, hhi⟩ with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk; obtain ⟨rfl, -⟩ := hk; exact ⟨_, rfl, by omega⟩))
    (fun {g pc l q ok sc} hat _ hFw hmax hnu hpd hrel hn hf hfin => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact tma_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietWg0.lean
/-! # Warpgroup 0's quiet row

Every pc of warpgroup 0's code (103-1841) holds a quiet instruction, a warp collective with a
static part (the elections), one of three waits (264, 272, 1184), or the mode vote at 578. The
waits cannot fail as a next event (`Prog.rowGen`), the vote steps with the other lanes of its
warp (`vote_quiet_steps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem wg0_code_all : (((kernel.code.drop 103).take 1739).zipIdx).all
    (fun p => decide (p.2 + 103 ∈ [264, 272, 1184, 578]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem wg0_wait_ops : [264, 272, 1184].all
    (fun pc => kernel.code[pc]?.any fun i => Sched.waitOp i.op) = true := by
  decide +kernel

/-- **Warpgroup 0's quiet row.** -/
theorem Prog.wg0Row (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.Wg0At L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  by_cases hv : e.pc = 578
  · have hX := hmax.1
    have hFw := follow_of hp X hX
    have hnu := Sched.safe_noUb (hs.2 X hX)
    have hR := hIn.bar hp X hX hFw
    exact vote_quiet_steps hp (Prog.nextEnv hp hs hmax) hs hFw
      (fun h => Prog.drained hp hpub hs hmax h)
      (vote_rel hp hX hFw hnu fun hg he => by
        obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
        exact ⟨q, h1, h2⟩) hpd hn hub hv
  · refine Prog.rowGen hIn hp hpub X (At := fun g pc => MbarRow.Wg0At L g pc ∧ pc ≠ 578)
      (Wp := (· ∈ [264, 272, 1184])) ?_ (fun {pc} hw => Prog.waitPcs wg0_wait_ops pc hw)
      ?_ ?_ hs hmax hpd hrel hn hub ⟨hat, hv⟩ hf
    · intro g pc hat ins hins
      obtain ⟨⟨-, hlo, hhi⟩, h578⟩ := hat
      rcases Prog.scanOf wg0_code_all pc hlo (by omega) ins hins with h | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · exact .inl (by simp [h])
        · exact .inl (by simp [h])
        · exact .inl (by simp [h])
        · exact (h578 h).elim
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · intro g pc l q ok sc hat hw hX hFw hn
      obtain ⟨⟨-, hlo, hhi⟩, -⟩ := hat
      rcases wg0_next hp hX hFw hn (fun f h => by cases h) ⟨hlo, hhi⟩ with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk
           obtain ⟨rfl, -⟩ := hk
           exact ⟨_, rfl, by omega⟩)
    · intro g pc l q ok sc hat hw hFw hmax hnu hpd hrel hn hf hfin
      obtain ⟨⟨-, hlo, hhi⟩, -⟩ := hat
      exact wg0_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietWg1.lean
/-! # Warpgroup 1's head and idle code: the quiet row

Pcs 1842-1849 (the register request, the shuffle at 1843 that reads the warp index, and the
dispatch) and 2587-2605 (the idle code) hold a quiet instruction or the shuffle, a warp collective
with an immediate static part. The code polls no mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

private theorem wg1_head_all : (((kernel.code.drop 1842).take 8).zipIdx).all
    (fun p => quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

private theorem wg1_idle_all : (((kernel.code.drop 2587).take 19).zipIdx).all
    (fun p => quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

/-- **Warpgroup 1's quiet row.** -/
theorem Prog.wg1Row (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.Wg1At L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, -, hpc⟩ := hat
  refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
  have h : quietOk ins.op || collInsB ins = true := by
    rcases hpc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact code_scan (a := 1842) (n := 8) (F := fun _ i => quietOk i.op || collInsB i)
        wg1_head_all e.pc hlo (by omega) ins hins
    · exact code_scan (a := 2587) (n := 19) (F := fun _ i => quietOk i.op || collInsB i)
        wg1_idle_all e.pc hlo (by omega) ins hins
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (by simpa [collInsB, CollIns] using h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NextRow.lean
/-! # A released lane steps, or has a next event

`Prog.nextRow`: the `next` row of the progress classes (`NextRow.Next`). A pending released lane
of a maximal execution of a safe launch steps, or its trace extends consistently by an event that
is no undefined behaviour (`next_all`, `Common/Export/NextAll.lean`), given what the lane's
instruction needs of the execution: its facts (`Prog.nextEnv`), every lane's drained stores
(`Prog.drained`), the warp facts (`coll_rel`, `vote_rel`, from every barrier's participant group,
`bar_group`), the allocations at column 0 (`Prog.allocZero`) and the final state of every
mbarrier of the lane's CTA once it has passed barrier 0 (`objects_final`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A pending released lane steps or has a next event.** -/
theorem Prog.nextRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Next P L m X := by
  intro hs hmax g hpd hrel
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := Sched.safe_noUb (hs.2 X hX)
  have hR := hIn.bar hp X hX hFw
  have hgrp : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id :=
    fun hg he => by
      obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
      exact ⟨q, h1, h2⟩
  exact next_all hp (Prog.nextEnv hp hs hmax) hs hFw (fun h => Prog.drained hp hpub hs hmax h)
    (coll_rel hp hX hFw hnu hgrp) (vote_rel hp hX hFw hnu hgrp)
    (fun hr n col hact => Prog.allocZero hIn hp hX hFw hr n col hact)
    (fun f hb => by
      rw [← List.take_length (l := X.tr g)] at hb
      exact objects_final hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) hpd.1 (.inr ⟨rfl, hrel⟩) hb f)
    hpd hrel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
