-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.PccClose
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Lib.RuleFrame

/-! ## Ref.EpilogueV5Run -/

section

public section

/-! # Local runs of the epilogue (`Ref/EpilogueV5Run.lean`)

`Run L g P Q`: from every state satisfying `P`, a certified local path reaches a state satisfying
`Q` or a state whose next step is undefined behaviour. Runs compose (`Run.trans`) and close a
post-event obligation of the `.deferred` epilogue machine (`post_run`).

The runs of the epilogue are built from four kinds of steps:

* `havoc_one`, `havoc_span`: unguarded local instructions that write none of the tracked
  registers. Their floating payload may fault (undefined behaviour); otherwise the instruction
  advances and keeps the tracked registers (`Lemmas.Hw.Register.RegisterFrame`, with `rulesFrame`:
  the kernel's assumptions only write the registers of their instruction).
* `skip_one`: a guarded instruction whose guard is false.
* `bra_one`: a branch whose guard holds.
* `Run.exact`, `Run.plain`: a certified path evaluated in full; off the software `exp2` sites a
  plain path runs as under no assumption (`execPath_all`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Runs -/

/-- Undefined behaviour at the next step of `t`. -/
abbrev UbAt (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∃ f, out kernel Assumptions.all L g t = .ev (.ub f)

/-- From every state satisfying `P` a certified local path reaches `Q` or undefined behaviour. -/
@[expose] def Run (L : Launch) (g : Nat) (P Q : TState → Prop) : Prop :=
  ∀ u, P u → ∃ path t', checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ (Q t' ∨ UbAt L g t')

/-- A state at `pc` with no sub-step, accumulator or fault, whose registers satisfy `R`. -/
@[expose] def St (pc : Nat) (R : (Nat → Option Value) → Prop) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ R t.regs

theorem Run.of_imp {P Q : TState → Prop} (h : ∀ t, P t → Q t) : Run L g P Q :=
  fun u hu => ⟨[], u, Step.checkCodeTable_nil, rfl, .inl (h u hu)⟩

theorem Run.trans {P Q R : TState → Prop} (h1 : Run L g P Q) (h2 : Run L g Q R) :
    Run L g P R := by
  intro u hu
  obtain ⟨p1, t1, hc1, hx1, hq⟩ := h1 u hu
  rcases hq with hq | hub
  · obtain ⟨p2, t2, hc2, hx2, hr⟩ := h2 t1 hq
    refine ⟨p1 ++ p2, t2, Step.checkCodeTable_append hc1 hc2, ?_, hr⟩
    rw [execPath_append, hx1, Option.bind_some, hx2]
  · exact ⟨p1, t1, hc1, hx1, .inr hub⟩

theorem Run.mono {P Q Q' : TState → Prop} (h : Run L g P Q) (hq : ∀ t, Q t → Q' t) :
    Run L g P Q' :=
  h.trans (Run.of_imp hq)

theorem Run.pre {P P' Q : TState → Prop} (hp : ∀ t, P' t → P t) (h : Run L g P Q) :
    Run L g P' Q :=
  (Run.of_imp hp).trans h

/-- A run that splits on a proposition. -/
theorem Run.cases {P Q : TState → Prop} (c : Prop) (h1 : c → Run L g P Q)
    (h2 : ¬ c → Run L g P Q) : Run L g P Q := by
  by_cases hc : c
  · exact h1 hc
  · exact h2 hc

/-- A certified path evaluated in full. -/
theorem Run.exact {P Q : TState → Prop} {path : List (Nat × Instr)}
    (hc : checkCodeTable kernel path)
    (h : ∀ u, P u → ∃ t', execPath Assumptions.all L g path u = some t' ∧ Q t') :
    Run L g P Q := by
  intro u hu
  obtain ⟨t', hx, hq⟩ := h u hu
  exact ⟨path, t', hc, hx, .inl hq⟩

/-! ## Strict runs -/

/-- From every state satisfying `P` a certified local path reaches `Q` (no undefined
behaviour on the way). -/
@[expose] def SRun (L : Launch) (g : Nat) (P Q : TState → Prop) : Prop :=
  ∀ u, P u → ∃ path t', checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ Q t'

theorem SRun.toRun {P Q : TState → Prop} (h : SRun L g P Q) : Run L g P Q := fun u hu => by
  obtain ⟨p, t', hc, hx, hq⟩ := h u hu
  exact ⟨p, t', hc, hx, .inl hq⟩

/-- A strict run reaches its target by local steps. -/
theorem SRun.tau {P Q : TState → Prop} (h : SRun L g P Q) {u : TState} (hu : P u) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ Q t' := by
  obtain ⟨p, t', hc, hx, hq⟩ := h u hu
  exact ⟨t', run_rtg (runPath_generic hc hx), hq⟩

theorem SRun.of_imp {P Q : TState → Prop} (h : ∀ t, P t → Q t) : SRun L g P Q :=
  fun u hu => ⟨[], u, Step.checkCodeTable_nil, rfl, h u hu⟩

theorem SRun.trans {P Q R : TState → Prop} (h1 : SRun L g P Q) (h2 : SRun L g Q R) :
    SRun L g P R := by
  intro u hu
  obtain ⟨p1, t1, hc1, hx1, hq⟩ := h1 u hu
  obtain ⟨p2, t2, hc2, hx2, hr⟩ := h2 t1 hq
  refine ⟨p1 ++ p2, t2, Step.checkCodeTable_append hc1 hc2, ?_, hr⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

theorem SRun.mono {P Q Q' : TState → Prop} (h : SRun L g P Q) (hq : ∀ t, Q t → Q' t) :
    SRun L g P Q' :=
  h.trans (SRun.of_imp hq)

theorem SRun.pre {P P' Q : TState → Prop} (hp : ∀ t, P' t → P t) (h : SRun L g P Q) :
    SRun L g P' Q :=
  (SRun.of_imp hp).trans h

/-- A certified path evaluated in full. -/
theorem SRun.exact {P Q : TState → Prop} {path : List (Nat × Instr)}
    (hc : checkCodeTable kernel path)
    (h : ∀ u, P u → ∃ t', execPath Assumptions.all L g path u = some t' ∧ Q t') :
    SRun L g P Q := by
  intro u hu
  obtain ⟨t', hx, hq⟩ := h u hu
  exact ⟨path, t', hc, hx, hq⟩

/-! ## Post-event obligations -/

/-- A run from the continuation to the successor closes the post-event obligation. -/
theorem post_run {e : Entry} {d d' : D} {ev : Event} {u : TState}
    (hn : Proof.Epilogue.Control.next e L g d ev = some (some d'))
    (hr : Run L g (· = u) (fun t => AtD e L g d' t ∧
      Proof.Epilogue.Control.Inv e (g % L.block) d')) :
    Step.Post (machine e L g) d ev u := by
  obtain ⟨path, t', hc, hx, hq⟩ := hr u rfl
  rcases hq with ⟨ha, hi⟩ | hub
  · exact Step.Post.good (C := machine e L g) hn hc hx (.inl ⟨ha, hi⟩)
  · exact Step.Post.good (C := machine e L g) hn hc hx (.inr hub)

/-! ## No assumption rules at the epilogue's plain instructions -/

theorem segFree_all {t : TState} (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

/-- The operations no assumption of the kernel reads: everything but floating arithmetic and
conversions. -/
@[expose] def plainOp : Op → Bool
  | .float _ | .cvt _ => false
  | _ => true

theorem localRule_all {t : TState} {op : Op} (hop : plainOp op = true) :
    ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.FloatForm.ofOp]
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.ApproxForm.ofOp]
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Assumptions.idealArith, Assumption.idealReal, h1]
  · simp [Assumptions.approx, Assumption.approxExact, h2]
  · rfl
  · simp only [Assumptions.lg2Exact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.divFullExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.negExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.bf16Exact]; cases op <;> simp_all [plainOp]
  all_goals rfl

theorem execLocalA_all {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

theorem execInstr_all {ins : Instr} {t : TState}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  simp only [execInstr, execLocalA_all (L := L) (g := g) hpc hop, Core.execLocalA_nil]

/-- A path of plain instructions off the software `exp2` sites. -/
@[expose] def PlainPath (p : List (Nat × Instr)) : Bool :=
  p.all fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op

theorem execPath_all : ∀ {p : List (Nat × Instr)} {t : TState}, PlainPath p = true →
    execPath Assumptions.all L g p t = execPath [] L g p t
  | [], _, _ => rfl
  | (pc, ins) :: rest, t, h => by
    simp only [PlainPath, List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [execPath]
    split_ifs with hpc
    · rw [execInstr_all (by rw [hpc]; exact h1) h2]
      congr 1
      funext t'
      exact execPath_all h3
    · rfl

/-- A certified plain path evaluated in full under no assumption. -/
theorem SRun.plain {P Q : TState → Prop} {path : List (Nat × Instr)}
    (hc : checkCodeTable kernel path) (hp : PlainPath path = true)
    (h : ∀ u, P u → ∃ t', execPath [] L g path u = some t' ∧ Q t') : SRun L g P Q :=
  SRun.exact hc fun u hu => by
    obtain ⟨t', hx, hq⟩ := h u hu
    exact ⟨t', (execPath_all hp).trans hx, hq⟩

/-- One certified unguarded plain instruction evaluated in full. -/
theorem SRun.one {P Q : TState → Prop} {pc : Nat} {op : Op}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (hp : plainOp op = true)
    (he : Assumptions.emuSites.contains pc = false)
    (h : ∀ u, P u → u.pc = pc ∧ u.fault = none ∧ ∃ t', execLocal L g u op = .ok t' ∧ Q t') :
    SRun L g P Q := by
  refine SRun.exact (path := [(pc, ⟨none, op⟩)])
    (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) fun u hu => ?_
  obtain ⟨hpc, hf, t', hx, hq⟩ := h u hu
  refine ⟨t', ?_, hq⟩
  rw [execPath_cons_some hpc (execInstr_unguarded hf hl
    ((execLocalA_all (L := L) (g := g) (by rw [hpc]; exact he) hp).trans hx))]
  rfl

theorem checkCodeTable_take {p : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel p) :
    checkCodeTable kernel (p.take n) := by
  unfold checkCodeTable at *
  rw [List.map_take, List.map_take, h]

theorem checkCodeTable_drop {p : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel p) :
    checkCodeTable kernel (p.drop n) := by
  unfold checkCodeTable at *
  rw [List.map_drop, List.map_drop, h]

theorem rulesFrame : Proof.RulesFrame Assumptions.all := Lib.rulesFrame

/-! ## Untracked instructions -/

/-- An operation that continues at the next position. -/
@[expose] def stepOp : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

/-- The instruction at `pc` is unguarded, local, continues at the next position, is not a
software `exp2` site, and writes none of the registers `S`. -/
@[expose] def havocOk (S : List Nat) (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ins => ins.guard.isNone && ins.op.isLocal && stepOp ins.op &&
      !Assumptions.emuSites.contains pc && (writesRegs ins.op).all (fun r => !S.contains r)
  | none => false

/-- `R` only reads the registers `S`. -/
@[expose] def Stable (S : List Nat) (R : (Nat → Option Value) → Prop) : Prop :=
  ∀ regs regs', R regs → (∀ r ∈ S, regs' r = regs r) → R regs'

theorem nextPc_of_stepOp {op : Op} (h : stepOp op = true) (pc : Nat) : nextPc op pc = pc + 1 := by
  cases op <;> simp_all [stepOp, nextPc]

theorem not_brx_of_stepOp {op : Op} (h : stepOp op = true) (pc : Nat) : ¬ BrxTarget op pc := by
  cases op <;> simp_all [stepOp, BrxTarget]

/-- One untracked instruction: it faults, or advances keeping the tracked registers. -/
theorem havoc_one {S : List Nat} {R : (Nat → Option Value) → Prop} {pc : Nat}
    (hS : Stable S R) (h : havocOk S pc = true) : Run L g (St pc R) (St (pc + 1) R) := by
  unfold havocOk at h
  split at h
  · rename_i ins hc
    obtain ⟨gd, op⟩ := ins
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, hl⟩, hs⟩, he⟩, hw⟩ := h
    intro u ⟨hpc, hsub, hacc, hf, hr⟩
    cases hx : execLocalA Assumptions.all L g u op with
    | error f =>
      refine ⟨[], u, Step.checkCodeTable_nil, rfl, .inr ⟨f, ?_⟩⟩
      exact out_ub hf (by rw [hpc]; exact hc) rfl hl hx
    | ok t1 =>
      have fr := execLocalA_frame rulesFrame hx
        (fun a ha L' g' t' ht' =>
          segFree_all (L := L') (g := g') (t := t') (by rw [ht', hpc]; exact he) a ha)
      refine ⟨[(pc, ⟨none, op⟩)], t1, Step.checkCodeTable_cons hc Step.checkCodeTable_nil, ?_,
        .inl ?_⟩
      · rw [execPath_cons_some hpc (execInstr_unguarded hf hl hx)]
        rfl
      · refine ⟨?_, fr.sub.trans hsub, fr.acc.trans hacc, fr.fault.trans hf, ?_⟩
        · rcases fr.pc with h1 | h1
          · rw [h1, nextPc_of_stepOp hs, hpc]
          · exact absurd h1 (not_brx_of_stepOp hs _)
        · refine hS _ _ hr fun r hrS => fr.regs r fun hrw => ?_
          have := hw r hrw
          rw [List.contains_iff_mem.mpr hrS] at this
          cases this
  · cases h

/-- A span of untracked instructions. -/
theorem havoc_span {S : List Nat} {R : (Nat → Option Value) → Prop} (hS : Stable S R) :
    ∀ (n a : Nat), (List.range' a n).all (havocOk S) = true →
      Run L g (St a R) (St (a + n) R)
  | 0, a, _ => Run.of_imp fun _ h => h
  | n + 1, a, h => by
    simp only [List.range'_succ, List.all_cons, Bool.and_eq_true] at h
    have h2 := havoc_span hS n (a + 1) h.2
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact (havoc_one hS h.1).trans h2

/-! ## Guarded skips and branches -/

/-- A guarded instruction whose guard is false. -/
theorem sskip_one {R : (Nat → Option Value) → Prop} {pc p : Nat} {neg : Bool} {op : Op}
    (hc : kernel.code[pc]? = some ⟨some (p, neg), op⟩)
    (hp : ∀ regs, R regs → ∃ b, regs p = some (.pred b) ∧ (b != neg) = false) :
    SRun L g (St pc R) (St (pc + 1) R) := by
  intro u ⟨hpc, hsub, hacc, hf, hr⟩
  obtain ⟨b, hb, hn⟩ := hp _ hr
  refine ⟨[(pc, ⟨some (p, neg), op⟩)], skip u, Step.checkCodeTable_cons hc Step.checkCodeTable_nil,
    ?_, ⟨by simp [skip, hpc], rfl, rfl, hf, hr⟩⟩
  rw [execPath_cons_some hpc (execInstr_guarded_false hf hb hn)]
  rfl

/-- A guarded instruction whose guard is false. -/
theorem skip_one {R : (Nat → Option Value) → Prop} {pc p : Nat} {neg : Bool} {op : Op}
    (hc : kernel.code[pc]? = some ⟨some (p, neg), op⟩)
    (hp : ∀ regs, R regs → ∃ b, regs p = some (.pred b) ∧ (b != neg) = false) :
    Run L g (St pc R) (St (pc + 1) R) :=
  (sskip_one hc hp).toRun

/-- A branch whose guard holds. -/
theorem sbra_one {R : (Nat → Option Value) → Prop} {pc tgt : Nat} {uni : Bool}
    {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ⟨gd, .bra tgt uni⟩)
    (he : Assumptions.emuSites.contains pc = false)
    (hg : ∀ t, St pc R t → guardHolds t gd = .ok true) :
    SRun L g (St pc R) (St tgt R) := by
  intro u hu
  obtain ⟨hpc, hsub, hacc, hf, hr⟩ := hu
  have hx : execInstr Assumptions.all L g ⟨gd, .bra tgt uni⟩ u = some { u with pc := tgt } := by
    rw [execInstr_all (by rw [hpc]; exact he) rfl]
    simp [execInstr, hf, hg u ⟨hpc, hsub, hacc, hf, hr⟩, Op.isLocal, Core.execLocalA_nil,
      execLocal, Op.rule, execBranch, pure, Except.pure]
  refine ⟨[(pc, ⟨gd, .bra tgt uni⟩)], { u with pc := tgt },
    Step.checkCodeTable_cons hc Step.checkCodeTable_nil, ?_, ⟨rfl, hsub, hacc, hf, hr⟩⟩
  rw [execPath_cons_some hpc hx]
  rfl

/-- A branch whose guard holds. -/
theorem bra_one {R : (Nat → Option Value) → Prop} {pc tgt : Nat} {uni : Bool}
    {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ⟨gd, .bra tgt uni⟩)
    (he : Assumptions.emuSites.contains pc = false)
    (hg : ∀ t, St pc R t → guardHolds t gd = .ok true) :
    Run L g (St pc R) (St tgt R) :=
  (sbra_one hc he hg).toRun

/-! ## Register writes of events -/

theorem setRegs_regs_of_not_mem (t : TState) :
    ∀ (rs : List Nat) (vs : List Value) (r : Nat), r ∉ rs → (setRegs t rs vs).regs r = t.regs r
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: ds, v :: vs, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [setRegs]
    rw [setRegs_regs_of_not_mem _ ds vs r h.2]
    simp [setReg, Function.update, h.1]

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end
