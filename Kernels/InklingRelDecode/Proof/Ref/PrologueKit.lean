-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Tactics.PccClose
public import Tactics.KernelRfl
public import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.ModEq
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Paths0
import Mathlib.Tactic.ClearExcept
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Paths1

/-! ## Ref.PrologueKit -/

section

public section

/-! # Tools for the prologue's V5 step proofs (`Ref/PrologueKit.lean`)

* No assumption of the kernel has a rule at the prologue's local instructions (`execInstr_plain`).
* `Walk path u P`: from `u`, the local instructions of the certified `path` reach a state of `P`
  or undefined behaviour (`walk_reach`). A local instruction whose operands are known runs by
  Core's rule (`walk_cons`); one that reads a register the concrete states do not name either
  faults or writes some value into its destination (`walk_local` with `int_shape`, `move_shape`).
* Templates of the event sites. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

/-! ## No assumption rules at the prologue's local instructions -/

/-- The operations without an assumption rule: everything but floating arithmetic and floating
conversions. -/
@[expose] def plainOp : Op → Bool
  | .float _ => false
  | .cvt c => match c.dst, c.src with
    | .int _ _, .int _ _ => true
    | _, _ => false
  | _ => true

theorem segFree_all {L : Launch} {g : Nat} {t : TState}
    (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

theorem localRule_all {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hop : plainOp op = true) : ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op with
    | cvt c =>
      obtain ⟨dst, src⟩ := c
      cases dst <;> cases src <;>
        simp_all [plainOp, Assumption.FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?]
    | _ => simp_all [plainOp, Assumption.FloatForm.ofOp]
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
  · simp only [Assumptions.bf16Exact]
    cases op with
    | cvt c =>
      obtain ⟨dst, src⟩ := c
      cases dst <;> cases src <;> simp_all [plainOp]
    | _ => simp_all [plainOp]
  all_goals rfl

/-- A local instruction of the prologue runs by Core's rule. -/
@[expose] def plainAt (pc : Nat) (ins : Instr) : Bool :=
  !(Assumptions.emuSites.contains pc) && plainOp ins.op

/-- The parameter loads of pcs 316 to 318, whose success depends on the launch's parameters: the
walks run them by their values and never tolerate their failure. -/
@[expose] def exactPc (pc : Nat) : Bool := pc == 316 || pc == 317 || pc == 318

/-- A local instruction whose failure a walk may tolerate: a plain one at no `exactPc`. -/
@[expose] def plainU (pc : Nat) (ins : Instr) : Bool := plainAt pc ins && !exactPc pc

theorem plainU_plain {pc : Nat} {ins : Instr} (h : plainU pc ins = true) : plainAt pc ins = true :=
  by simp only [plainU, Bool.and_eq_true] at h; exact h.1

theorem plainU_ne {pc : Nat} {ins : Instr} (h : plainU pc ins = true) : exactPc pc = false := by
  simp only [plainU, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

theorem execLocalA_plain {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

theorem execInstr_plain {L : Launch} {g pc : Nat} {ins : Instr} {t : TState} (hpc : t.pc = pc)
    (hp : plainAt pc ins = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
  simp only [execInstr, execLocalA_plain (hpc ▸ hp.1) hp.2, Core.execLocalA_nil]

/-! ## Walks over certified local paths -/

/-- Undefined behaviour of a local step: a faulted state, or a local instruction whose step
fails. (No event template is ever undefined behaviour here.) -/
@[expose] def LocalUb (L : Launch) (g : Nat) (t : TState) : Prop :=
  (∃ f, out kernel Assumptions.all L g t = .ev (.ub f)) ∧
    (t.fault ≠ none ∨ ∃ ins, kernel.code[t.pc]? = some ins ∧ ins.op.isLocal = true ∧
      exactPc t.pc = false)

/-- From `u` the thread reaches, by local steps, a state of `P` or the undefined behaviour of a
local step. -/
@[expose] def Reach (L : Launch) (g : Nat) (u : TState) (P : TState → Prop) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ (P t' ∨ LocalUb L g t')

/-- From `u`, the local instructions of `path` (if it is the code's) reach `P` or UB. -/
@[expose] def Walk (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState)
    (P : TState → Prop) : Prop :=
  checkCodeTable kernel path → Reach L g u P

variable {L : Launch} {g : Nat}

theorem reach_here {u : TState} {P : TState → Prop} (h : P u) : Reach L g u P :=
  ⟨u, .refl, .inl h⟩

theorem reach_ub {u : TState} {P : TState → Prop} {f : Fault}
    (h : out kernel Assumptions.all L g u = .ev (.ub f))
    (hl : u.fault ≠ none ∨ ∃ ins, kernel.code[u.pc]? = some ins ∧ ins.op.isLocal = true ∧
      exactPc u.pc = false) :
    Reach L g u P :=
  ⟨u, .refl, .inr ⟨⟨f, h⟩, hl⟩⟩

theorem reach_fault {u : TState} {P : TState → Prop} {f : Fault} (h : u.fault = some f) :
    Reach L g u P :=
  reach_ub (Step.out_fault h) (.inl (by rw [h]; simp))

/-- Local undefined behaviour is undefined behaviour. -/
theorem LocalUb.ub {t : TState} (h : LocalUb L g t) :
    ∃ f, out kernel Assumptions.all L g t = .ev (.ub f) := h.1

theorem reach_tau {u u1 : TState} {P : TState → Prop}
    (h : Tau kernel Assumptions.all L g u u1) (h1 : Reach L g u1 P) : Reach L g u P := by
  obtain ⟨t', ht, hp⟩ := h1
  exact ⟨t', .head h ht, hp⟩

theorem reach_trans {u : TState} {P : TState → Prop} (h : Reach L g u (fun t => Reach L g t P)) :
    Reach L g u P := by
  obtain ⟨t1, h1, hp | hub⟩ := h
  · obtain ⟨t2, h2, hq⟩ := hp
    exact ⟨t2, h1.trans h2, hq⟩
  · exact ⟨t1, h1, .inr hub⟩

theorem reach_mono {u : TState} {P P' : TState → Prop} (h : ∀ t, P t → P' t)
    (hr : Reach L g u P) : Reach L g u P' := by
  obtain ⟨t', ht, hp | hub⟩ := hr
  · exact ⟨t', ht, .inl (h _ hp)⟩
  · exact ⟨t', ht, .inr hub⟩

theorem walk_nil {u : TState} {P : TState → Prop} (h : P u) : Walk L g [] u P :=
  fun _ => reach_here h

theorem walk_reach {path : List (Nat × Instr)} {u : TState} {P : TState → Prop}
    (ht : checkCodeTable kernel path) (h : Walk L g path u P) : Reach L g u P := h ht

private theorem table_tail {pc : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (ht : checkCodeTable kernel ((pc, ins) :: rest)) : checkCodeTable kernel rest := by
  simp only [checkCodeTable, List.map_cons, List.cons.injEq] at ht; exact ht.2

private theorem table_head {pc : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (ht : checkCodeTable kernel ((pc, ins) :: rest)) : kernel.code[pc]? = some ins :=
  codeTable_getElem? ht (by simp)

/-- A local instruction whose step is known. -/
theorem walk_cons {pc : Nat} {ins : Instr} {rest : List (Nat × Instr)} {u u1 : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainAt pc ins = true)
    (h1 : execInstr [] L g ins u = some u1) (hr : Walk L g rest u1 P) :
    Walk L g ((pc, ins) :: rest) u P := by
  intro ht
  have hrun := runPath_generic (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    (path := [(pc, ins)]) (t := u) (t' := u1)
    (Step.checkCodeTable_cons (table_head ht) Step.checkCodeTable_nil)
    (by rw [execPath_step hpc ((execInstr_plain hpc hp).trans h1) rfl])
  obtain ⟨t', h2, hq⟩ := hr (table_tail ht)
  exact ⟨t', (run_rtg hrun).trans h2, hq⟩

/-- An unguarded local instruction: it faults (undefined behaviour) or continues. -/
theorem walk_local {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true)
    (hr : ∀ u1, execLocal L g u op = .ok u1 → Walk L g rest u1 P) :
    Walk L g ((pc, ⟨none, op⟩) :: rest) u P := by
  intro ht
  have hc : kernel.code[u.pc]? = some ⟨none, op⟩ := hpc ▸ table_head ht
  have hne : exactPc u.pc = false := hpc ▸ plainU_ne hp
  have hp' := plainU_plain hp
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp'
  have hA := execLocalA_plain (L := L) (g := g) (t := u) (hpc ▸ hp'.1) hp'.2
  cases he : execLocal L g u op with
  | error f => exact reach_ub (out_ub hf hc rfl hloc (hA.trans he)) (.inr ⟨_, hc, hloc, hne⟩)
  | ok u1 =>
    exact reach_tau (out_tau hf hc rfl hloc (hA.trans he)) (hr u1 he (table_tail ht))

/-- A walk that ends where a reach starts. -/
theorem walk_then {path : List (Nat × Instr)} {u : TState} {P : TState → Prop}
    (h : Walk L g path u (fun t => Reach L g t P)) : Walk L g path u P :=
  fun ht => reach_trans (h ht)

theorem table_split {p1 p2 : List (Nat × Instr)} (ht : checkCodeTable kernel (p1 ++ p2)) :
    checkCodeTable kernel p1 ∧ checkCodeTable kernel p2 := by
  unfold checkCodeTable at *
  rw [List.map_append, List.map_append] at ht
  exact List.append_inj ht (by simp)

/-- Walks compose. -/
theorem walk_append {p1 p2 : List (Nat × Instr)} {u : TState} {P : TState → Prop}
    (h : Walk L g p1 u (fun t => Walk L g p2 t P)) : Walk L g (p1 ++ p2) u P := by
  intro ht
  obtain ⟨h1, h2⟩ := table_split ht
  exact reach_trans (reach_mono (fun _ hw => hw h2) (h h1))

/-- A guarded instruction whose guard is false is skipped. -/
theorem walk_skip {pc p : Nat} {neg b : Bool} {op : Op} {rest : List (Nat × Instr)}
    {u : TState} {P : TState → Prop} (hpc : u.pc = pc) (hf : u.fault = none)
    (hr : u.regs p = some (.pred b)) (hb : (b != neg) = false)
    (hw : Walk L g rest (skip u) P) : Walk L g ((pc, ⟨some (p, neg), op⟩) :: rest) u P := by
  intro ht
  have hc : kernel.code[u.pc]? = some ⟨some (p, neg), op⟩ := hpc ▸ table_head ht
  have hg : guardHolds u (some (p, neg)) = .ok false := by
    simp [guardHolds, readReg, hr, hb, bind, Except.bind, pure, Except.pure]
  exact reach_tau (out_skip hf hc hg) (hw (table_tail ht))

/-! ## Instructions that write one register -/

/-- The integer operations without a carry. -/
@[expose] def noCarry : IntOp → Bool
  | .addCarry .. | .subCarry .. | .madCarry .. => false
  | _ => true

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A single-destination integer instruction without a carry writes its destination. -/
theorem int_shape {t u : TState} {op : IntOp} {ty : DType} {sat : Bool} {d : Nat}
    {srcs : List Opnd} (hc : noCarry op = true)
    (h : execInt L g t ⟨op, ty, sat, [some d], srcs⟩ = .ok u) :
    ∃ v, u = PTX.next (setReg t d v) := by
  unfold execInt at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  all_goals first | (simp [noCarry] at hc; done) | skip
  all_goals
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h; done))
  all_goals (try contradiction)
  all_goals (try (simp only [List.cons.injEq, Option.some.injEq, and_true, reduceCtorEq,
    and_false, false_and] at *; subst_vars))
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | (cases h; done)
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | (exfalso; simp_all)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A scalar or packing move writes its destination. -/
theorem move_shape {t u : TState} {k : MoveKind} {ty : DType} {d : Nat} {srcs : List Opnd}
    (hk : k = .scalar ∨ k = .pack)
    (h : execMove L g t (.move ⟨k, ty, [some d], srcs⟩) = .ok u) :
    ∃ v, u = PTX.next (setReg t d v) := by
  unfold execMove at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases hk with rfl | rfl
  all_goals
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h; done))
  all_goals (try contradiction)
  all_goals (try (simp only [List.cons.injEq, Option.some.injEq, and_true, reduceCtorEq,
    and_false, false_and] at *; subst_vars))
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | (cases h; done)
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | (exfalso; simp_all)

/-- A local integer instruction of one destination writes it (when it does not fault). -/
theorem local_int_shape {t u : TState} {i : IntInstr} {d : Nat}
    (hr : (Op.int i).rule = some .threadInt) (hd : i.dsts = [some d]) (hc : noCarry i.op = true)
    (h : execLocal L g t (.int i) = .ok u) : ∃ v, u = PTX.next (setReg t d v) := by
  simp only [execLocal, hr] at h
  obtain ⟨op, ty, sat, ds, srcs⟩ := i
  simp only at hd hc; subst hd
  exact int_shape hc h

/-- A local scalar or packing move writes its destination. -/
theorem local_move_shape {t u : TState} {m : MoveInstr} {d : Nat}
    (hr : (Op.move m).rule = some .threadMove) (hd : m.dsts = [some d])
    (hk : m.kind = .scalar ∨ m.kind = .pack)
    (h : execLocal L g t (.move m) = .ok u) : ∃ v, u = PTX.next (setReg t d v) := by
  simp only [execLocal, hr] at h
  obtain ⟨k, ty, ds, srcs⟩ := m
  simp only at hd hk; subst hd
  exact move_shape hk h

/-- A walk step over an instruction that writes one register: it faults, or the walk continues
with some value in the register. -/
theorem walk_write {pc d : Nat} {op : Op} {rest : List (Nat × Instr)} {u : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true)
    (hs : ∀ u1, execLocal L g u op = .ok u1 → ∃ v, u1 = PTX.next (setReg u d v))
    (hr : ∀ v, Walk L g rest (PTX.next (setReg u d v)) P) :
    Walk L g ((pc, ⟨none, op⟩) :: rest) u P :=
  walk_local hpc hp hf hloc fun u1 hu => by
    obtain ⟨v, rfl⟩ := hs u1 hu
    exact hr v

/-! ## Templates of the event sites -/

theorem widen_all (pc : Nat) (m : Tmpl) : widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl
  simp [widenMbarScope, h]

theorem fires_ub_some {pc : Nat} {f : Fault} {e : Event} {u : TState}
    (h : Fires pc (.ub f) e (some u)) : False := by
  simp [Fires] at h

/-- A continuing `mbarrier.init` advances. -/
theorem init_fires {t u : TState} {pc r : Nat} {off : Int} {cnt : Opnd} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarInit r off cnt)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, widen_all, tmaTmpl] at hf
  cases hm : mbarLoc L g t r off with
  | error f =>
    simp only [hm, ofExec, bind, Except.bind] at hf; exact (fires_ub_some hf).elim
  | ok m =>
    cases hn : readBits L g t 32 cnt with
    | error f =>
      simp only [hm, hn, ofExec, bind, Except.bind] at hf; exact (fires_ub_some hf).elim
    | ok n =>
      simp only [hm, hn, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split_ifs at hf
      · exact Step.fires_cont rfl hf
      · exact (fires_ub_some hf).elim

/-- A continuing `mbarrier.arrive` (no state destination) advances. -/
theorem arrive_fires {t u : TState} {pc base : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarArrive base off tx count false rel sc
      none)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, widen_all, tmaTmpl, Bool.false_eq_true, ↓reduceIte] at hf
  rcases hm : mbarLoc L g t base off with f | m
  · simp only [hm, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hb : readBits L g t 32 tx with f | x
  · simp only [hm, hb, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hn : readBits L g t 32 count with f | y
  · simp only [hm, hb, hn, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  simp only [hm, hb, hn, ofExec, bind, Except.bind, pure, Except.pure, mbarStateDest_none] at hf
  exact Step.fires_cont rfl hf

/-- A continuing unicast tensor copy advances. -/
theorem copy_fires {t u : TState} {pc dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false false dst off map cs mb moff none .tile)) e (some u)) :
    u = PTX.next t := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor false false dst off map cs mb moff none
      .tile)) e (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := false) (grp := false)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := .tile)
    with ⟨f, hT⟩ | ⟨a, s, hT⟩
  · rw [hT] at hf'; exact (fires_ub_some hf').elim
  · rw [hT] at hf'; exact Step.fires_cont rfl hf'

/-- A continuing weak global load writes its destinations from the read bytes. -/
theorem load_fires {t u : TState} {pc base w : Nat} {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some .global)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t a.regs bs := by
  simp only [eventTmpl, memTmpl_direct_weakLoad hr hl hb hk hs, loadTmpl, hnc,
    Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · exact absurd hf.2 (by simp)
  · obtain ⟨bs, -, rfl, hu⟩ := hf
    exact ⟨_, bs, rfl, Option.some.inj hu⟩

theorem full_mask (k : Nat) (hk : k < 32) :
    electMember (truncBits 32 (BitVec.ofInt 64 (-1))).toNat k := by
  revert k; decide +kernel

theorem lane_lt : laneOf L g < 32 := Nat.mod_lt _ (by decide)

/-- The full-mask `elect.sync` writes the leader's lane and the election predicate. -/
theorem elect_fires {t u : TState} {pc d p : Nat} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩)) e (some u)) :
    ∃ mask inst leader, e = ⟨pc, .elect mask inst leader⟩ ∧
      u = PTX.next (setReg (setReg t d (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  have hrule : WarpInstr.rule ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩ =
      some .threadElect := rfl
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl, hm, full_mask _ lane_lt, ↓reduceIte] at hf
  obtain ⟨inst, leader, rfl, hu⟩ := hf
  exact ⟨_, inst, leader, rfl, Option.some.inj hu⟩

/-! ## Register anchors as numbers -/

theorem rX : regX = 478 := by kernel_rfl
theorem rY : regY = 479 := by kernel_rfl
theorem rZ : regZ = 480 := by kernel_rfl
theorem rFirst : regFirst = 610 := by kernel_rfl
theorem rLen : regLen = 481 := by kernel_rfl
theorem rPrior : regPrior = 482 := by kernel_rfl
theorem rNbias : regNbias = 483 := by kernel_rfl
theorem rPast7 : regPast7 = 484 := by kernel_rfl
theorem rBiasOff : regBiasOff = 485 := by kernel_rfl
theorem rShift : regShift = 636 := by kernel_rfl
theorem rNum : regNum = 486 := by kernel_rfl
theorem rLimit : regLimit = 487 := by kernel_rfl
theorem rTid127 : regTid127 = 488 := by kernel_rfl
theorem rHead6 : regHead6 = 490 := by kernel_rfl
theorem rWarp0 : regWarp0 = 40 := by kernel_rfl
theorem rSmem : regSmem = 666 := by kernel_rfl
theorem rN : regN = 492 := by kernel_rfl
theorem rN3 : regN3 = 493 := by kernel_rfl
theorem rSplit128 : regSplit128 = 1912 := by kernel_rfl
theorem rArrG : regArrG = 177 := by kernel_rfl
theorem rLow64 : regLow64 = 59 := by kernel_rfl
theorem rTokens : regTokens = 533 := by kernel_rfl
theorem rLse : regLse = 2024 := by kernel_rfl
theorem rOut : regOut = 2023 := by kernel_rfl
theorem rBase256 : regBase256 = 491 := by kernel_rfl
theorem rZero16 : regZero16 = 199 := by kernel_rfl
theorem rFinal : regFinal = 792 := by kernel_rfl

theorem rQry (k : Fin 4) : regQry k = 81 + k.val := by revert k; decide +kernel
theorem rMbar (j : Fin 12) : regMbar j = 613 + j.val := by revert j; decide +kernel
theorem rInitG (j : Fin 12) : regInitG j = 26 + j.val := by revert j; decide +kernel
theorem rCopyG (b : Fin 3) (j : Fin 4) :
    regCopyG b j = [54, 64, 73].getD b.val 0 + j.val := by revert b j; decide +kernel
theorem rReq (i : Fin 3) : regReq i = 2055 + i.val := by revert i; decide +kernel
theorem rReq4 : regReq4 = 2058 := by kernel_rfl
theorem rQBase : regQBase = 791 := by kernel_rfl
theorem rStq (i : Fin 8) : regStq i = 746 + 5 * i.val := by revert i; decide +kernel
theorem rBtRow : regBtRow = 1955 := by kernel_rfl
theorem rLaneCol : regLaneCol = 489 := by kernel_rfl
theorem rQPtr (gp : Fin 4) : regQPtr gp = 1951 + gp.val := by revert gp; decide +kernel
theorem rLane (j : Fin 64) : regLane j = 2077 + j.val := by revert j; decide +kernel
theorem rOff (b : Fin 3) : regOff b = [1912, 712, 734].getD b.val 0 := by revert b; decide +kernel
theorem rBlk (b : Fin 3) (h : Fin 2) : regBlk b h = 2071 + 2 * b.val + h.val := by
  revert b h; decide +kernel
theorem rCb (b : Fin 3) : regCb b = [682, 718, 740].getD b.val 0 := by revert b; decide +kernel
theorem rBc (b : Fin 3) : regBc b = [693, 714, 736].getD b.val 0 := by revert b; decide +kernel
theorem rDst (b : Fin 3) (j : Fin 4) : regDst b j =
    ([[682, 685, 688, 690], [702, 705, 708, 710], [724, 727, 730, 732]].getD b.val []).getD
      j.val 0 := by
  revert b j; decide +kernel

/-- The registers the prologue writes. -/
theorem writes_eq : prologueWrites =
    [478, 479, 480, 2058, 2055, 610, 610, 2056, 611, 611, 481, 2057, 612, 612, 482, 625, 626, 483,
     627, 628, 629, 484, 630, 631, 632, 633, 634, 485, 635, 636, 637, 486, 487, 488, 638, 639, 640,
     489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643, 189, 644, 81, 82, 83, 39, 84, 645,
     646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 490,
     190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659,
     660, 661, 662, 663, 664, 1951, 1952, 1953, 1954, 40, 665, 41, 26, 666, 613, 667, 42, 27, 614,
     668, 43, 28, 615, 669, 44, 29, 616, 670, 45, 30, 617, 671, 46, 31, 618, 672, 47, 32, 619, 673,
     48, 33, 620, 674, 49, 34, 621, 675, 50, 35, 622, 676, 51, 36, 623, 677, 52, 37, 624, 678, 679,
     680, 492, 493, 53, 1912, 177, 691, 1955, 692, 2071, 681, 681, 494, 684, 495, 693, 694, 58, 59,
     54, 695, 696, 682, 697, 683, 698, 60, 55, 685, 686, 2072, 687, 687, 689, 699, 61, 56, 688,
     700, 62, 57, 690, 63, 711, 712, 713, 2073, 701, 701, 704, 714, 715, 68, 64, 716, 717, 718,
     702, 719, 703, 720, 69, 65, 705, 706, 2074, 707, 707, 709, 721, 70, 66, 708, 722, 71, 67, 710,
     72, 733, 734, 735, 2075, 723, 723, 726, 736, 737, 77, 73, 738, 739, 740, 724, 741, 725, 742,
     78, 74, 727, 728, 2076, 729, 729, 731, 743, 79, 75, 730, 744, 80, 76, 732, 533, 2024, 2023,
     491, 2205, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090,
     2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105,
     2106, 2107, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120,
     2121, 2122, 2123, 2124, 2125, 2126, 2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135,
     2136, 2137, 2138, 2139, 2140, 199, 198, 198, 200, 200, 201, 201, 202, 202, 203, 203, 204, 204,
     205, 205, 206, 206, 207, 207, 208, 208, 209, 209, 210, 210, 211, 211, 212, 212, 213, 213, 214,
     214, 215, 215, 216, 216, 217, 217, 218, 218, 219, 219, 220, 220, 221, 221, 222, 222, 223, 223,
     224, 224, 225, 225, 226, 226, 227, 227, 228, 228, 229, 229, 230, 230, 231, 231, 232, 232, 233,
     233, 234, 234, 235, 235, 236, 236, 237, 237, 238, 238, 239, 239, 240, 240, 241, 241, 242, 242,
     243, 243, 244, 244, 245, 245, 246, 246, 247, 247, 248, 248, 249, 249, 250, 250, 251, 251, 252,
     252, 253, 253, 254, 254, 255, 255, 256, 256, 257, 257, 258, 258, 259, 259, 260, 260, 261, 261,
     262, 262, 786, 787, 788, 789, 790, 791, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756,
     757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775,
     776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 792] := by kernel_rfl

/-! ## Frames and the entry registers -/

theorem frame_over {R0 regs : Nat → Option Value} {m : List (Nat × Value)}
    (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r)
    (hm : (m.map Prod.fst).all (fun k => decide (k ∈ prologueWrites)) = true) :
    ∀ r, r ∉ prologueWrites → toRegsOver m regs r = R0 r := by
  intro r hr
  rw [toRegsOver_of_fresh, hF r hr]
  rw [freshFrom_iff]
  intro hmem
  have := List.all_eq_true.mp hm r hmem
  simp only [decide_eq_true_eq] at this
  exact hr this

/-- The registers of the entry contract, as numbers, in a state with the prologue's frame. -/
theorem entry_regs {Q : Params} {L : Launch} {g : Nat} {w : Value} {R0 regs : Nat → Option Value}
    (hR : Entry Q L g w R0) (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r) :
    regs 3 = some (.pred (decide (g % L.block < 32))) ∧ regs 462 = some (b32 (g % L.block)) ∧
    regs 463 = some w ∧ regs 464 = some (b32 (g % L.block / 32)) ∧
    regs 532 = some (b32 Q.splits) ∧ regs 531 = some (b32 Q.headCols) ∧
    regs 530 = some (b32 Q.headRows) ∧ regs 529 = some (b32 Q.pageRows) ∧
    regs 528 = some (b32 Q.strideBt) ∧ regs 2020 = some (b64 Q.btBase) ∧
    regs 1949 = some (.ptr 64 true (.param (param "1")) 0) ∧
    regs 534 = some (b32 L.sharedBase) ∧ regs 527 = some (b32 Q.strideRel) ∧
    regs 526 = some (b32 Q.strideQ) ∧ regs 2022 = some (b64 Q.cuBase) ∧
    regs 2021 = some (b64 Q.seqBase) ∧ regs 2019 = some (b64 Q.relBase) ∧
    regs 2018 = some (b64 Q.qBase) := by
  have a1 : Ref.Startup.regP3 = 3 := by kernel_rfl
  have a2 : Ref.Startup.regTid = 462 := by kernel_rfl
  have a3 : Ref.Startup.regSplits = 532 := by kernel_rfl
  have a4 : Ref.Startup.regHeadCols = 531 := by kernel_rfl
  have a5 : Ref.Startup.regHeadRows = 530 := by kernel_rfl
  have a6 : Ref.Startup.regPageRows = 529 := by kernel_rfl
  have a7 : Ref.Startup.regStrideBt = 528 := by kernel_rfl
  have a8 : Ref.Startup.regBt = 2020 := by kernel_rfl
  have a9 : Ref.Startup.regKvDesc = 1949 := by kernel_rfl
  have a10 : Ref.Startup.regSmem = 534 := by kernel_rfl
  have a11 : Ref.Startup.regTmem = 463 := by kernel_rfl
  have a12 : Ref.Startup.regWarp = 464 := by kernel_rfl
  have a14 : Ref.Startup.regStrideRel = 527 := by kernel_rfl
  have a15 : Ref.Startup.regStrideQ = 526 := by kernel_rfl
  have a17 : Ref.Startup.regCu = 2022 := by kernel_rfl
  have a18 : Ref.Startup.regSeq = 2021 := by kernel_rfl
  have a19 : Ref.Startup.regRel = 2019 := by kernel_rfl
  have a20 : Ref.Startup.regQ = 2018 := by kernel_rfl
  have hw : ∀ r ∈ [3, 462, 463, 464, 532, 531, 530, 529, 528, 2020, 1949, 534, 527, 526, 2022,
      2021, 2019, 2018], r ∉ prologueWrites := by
    rw [writes_eq]; decide +kernel
  have f := fun r (h : r ∈ [3, 462, 463, 464, 532, 531, 530, 529, 528, 2020, 1949, 534, 527, 526,
      2022, 2021, 2019, 2018]) => hF r (hw r h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (f 3 (by simp)).trans (a1 ▸ hR.p3)
  · exact (f 462 (by simp)).trans (a2 ▸ hR.tid)
  · exact (f 463 (by simp)).trans (a11 ▸ hR.tmem)
  · exact (f 464 (by simp)).trans (a12 ▸ hR.warp)
  · exact (f 532 (by simp)).trans (a3 ▸ hR.splits)
  · exact (f 531 (by simp)).trans (a4 ▸ hR.headCols)
  · exact (f 530 (by simp)).trans (a5 ▸ hR.headRows)
  · exact (f 529 (by simp)).trans (a6 ▸ hR.pageRows)
  · exact (f 528 (by simp)).trans (a7 ▸ hR.strideBt)
  · exact (f 2020 (by simp)).trans (a8 ▸ hR.bt)
  · exact (f 1949 (by simp)).trans (a9 ▸ hR.kvDesc)
  · exact (f 534 (by simp)).trans (a10 ▸ hR.smem)
  · exact (f 527 (by simp)).trans (a14 ▸ hR.strideRel)
  · exact (f 526 (by simp)).trans (a15 ▸ hR.strideQ)
  · exact (f 2022 (by simp)).trans (a17 ▸ hR.cu)
  · exact (f 2021 (by simp)).trans (a18 ▸ hR.seq)
  · exact (f 2019 (by simp)).trans (a19 ▸ hR.rel)
  · exact (f 2018 (by simp)).trans (a20 ▸ hR.q)

/-! ## The master step combinator -/

/-- The post-event obligation of a prologue site for the instruction `ins`: a stop, a successor
reached by local steps (or the undefined behaviour of a local step), or a dead step. -/
@[expose] def Post (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (ins : Instr) :
    Prop :=
  ∀ {t e u}, AtD Q L g w d t → inv L g d →
    Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    next Q L g d e = some none ∨
    (∃ d', next Q L g d e = some (some d') ∧ Reach L g u (fun t' => AtD Q L g w d' t' ∧
      inv L g d')) ∨
    (next Q L g d e = none ∧ UbEnd kernel Assumptions.all L g u)

/-- **A prologue site's step obligation, with its post-event obligation**. -/
structure StepAtR (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) : Prop where
  step : (machine Q L g w).StepAt d
  post : ∃ ins, kernel.code[Site.pc d.site]? = some ins ∧ Post Q L g w d ins

/-- **A prologue site's step obligation** from its code, its guard and, for every continuing
firing, a stop, a successor reached by local steps (or undefined behaviour), or a fault. -/
theorem stepAt_reach {Q : Params} {w : Value} {d : D} {ins : Instr}
    (hcode : kernel.code[Site.pc d.site]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : inv L g d → guardOk L g d ins.guard)
    (hpost : Post Q L g w d ins) : StepAtR Q L g w d where
  step := {
    site := fun hi => ⟨ins, hcode, hloc, hguard hi⟩
    step := by
      intro t e u ins' ha hi hc hf
      obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
      rcases hpost ha hi hf with hn | ⟨d', hn, t', hr, hp | hub⟩ | hd
      · exact .inl (.inl hn)
      · exact .inl (.inr ⟨d', t', hn, hr, .inl hp⟩)
      · exact .inl (.inr ⟨d', t', hn, hr, .inr hub.ub⟩)
      · exact .inr hd }
  post := ⟨ins, hcode, hpost⟩

/-- A successor reached by a walk. -/
theorem post_walk {Q : Params} {w : Value} {d d' : D} {e : Event} {u : TState}
    {path : List (Nat × Instr)} (hn : next Q L g d e = some (some d'))
    (ht : checkCodeTable kernel path)
    (hw : Walk L g path u (fun t' => AtD Q L g w d' t' ∧ inv L g d')) :
    next Q L g d e = some none ∨
      (∃ d', next Q L g d e = some (some d') ∧ Reach L g u (fun t' => AtD Q L g w d' t' ∧
        inv L g d')) ∨
      (next Q L g d e = none ∧ UbEnd kernel Assumptions.all L g u) :=
  .inr (.inl ⟨d', hn, hw ht⟩)

/-- A faulted continuation of a followed event. -/
theorem post_fault {Q : Params} {w : Value} {d d' : D} {e : Event} {u : TState} {f : Fault}
    (hn : next Q L g d e = some (some d')) (hf : u.fault = some f) :
    next Q L g d e = some none ∨
      (∃ d', next Q L g d e = some (some d') ∧ Reach L g u (fun t' => AtD Q L g w d' t' ∧
        inv L g d')) ∨
      (next Q L g d e = none ∧ UbEnd kernel Assumptions.all L g u) :=
  .inr (.inl ⟨d', hn, reach_fault hf⟩)

/-! ## Post-event states in overlay form -/

theorem next_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool) (sub : Nat)
    (acc : List Value) :
    PTX.next ⟨pc, regs, cf, sub, acc, none⟩ =
      ⟨pc + 1, toRegsOver [] regs, cf, sub, acc, none⟩ :=
  rfl

theorem over_update (r : Nat) (v : Value) (regs : Nat → Option Value) :
    Function.update regs r (some v) = toRegsOver [(r, v)] regs := by
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

theorem next_setReg_over (pc r : Nat) (v : Value) (regs : Nat → Option Value)
    (cf : Option Bool) (sub : Nat) (acc : List Value) :
    PTX.next (setReg ⟨pc, regs, cf, sub, acc, none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, sub, acc, none⟩ := by
  simp only [PTX.next, setReg, over_update]

theorem next_setReg2_over (pc r1 r2 : Nat) (v1 v2 : Value) (regs : Nat → Option Value)
    (cf : Option Bool) (sub : Nat) (acc : List Value) :
    PTX.next (setReg (setReg ⟨pc, regs, cf, sub, acc, none⟩ r1 v1) r2 v2) =
      ⟨pc + 1, toRegsOver [(r2, v2), (r1, v1)] regs, cf, sub, acc, none⟩ := by
  simp only [PTX.next, setReg, over_update]
  congr 1

/-- A load's continuation with valid bytes. -/
theorem afterLoad_over {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {bs : List (Option Byte)} {v : Value} (hv : rebuild 3 bs = .ok v) :
    afterLoad ⟨pc, regs, cf, 0, [], none⟩ [r] bs =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, 0, [], none⟩ := by
  rw [afterLoad_ok rfl rfl hv]
  simp only [setReg, over_update]

/-- A load's continuation with invalid bytes faults. -/
theorem afterLoad_fault {t : TState} {ds : List Nat} {bs : List (Option Byte)} {f : Fault}
    (hv : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hv]

/-! ## The invariant across sites -/

/-- The payload condition holds after pc 130 whenever the request words are unchanged. -/
theorem payload_keep {d d' : D} (hp : Payload d) (h130 : 130 ≤ d.site.pc)
    (hf : d'.first = d.first) (hl : d'.last = d.last) : Payload d' :=
  ⟨fun _ => hf ▸ hp.1 (by omega), fun _ => hf ▸ hl ▸ hp.2 h130⟩

/-! ## Closing concrete states -/

theorem trunc32_ofNat (x : Nat) :
    truncBits 32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

/-- The frame through an overlay of prologue writes. -/
macro "pframe" hF:term : tactic =>
  `(tactic| exact frame_over $hF (by
      simp only [List.map_cons, List.map_nil]
      rw [writes_eq]
      decide +kernel))

/-- Read registers through a symbolic overlay (no closing `decide`). -/
macro "pread" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
      PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
      PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
      PTX.V5.Cert.toRegs_insReg_apply, PTX.V5.Cert.toRegsOver_insReg,
      PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
      Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      beq_self_eq_true, ↓reduceIte, $ts,*])

/-- A register equation of a concrete state in overlay form. -/
macro "pval" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pread [$ts,*])
    try (simp only [Option.some.injEq, Value.bits.injEq, Value.pred.injEq, true_and, u32, b32,
      b64, trunc32_ofNat, Nat.add_zero, $ts,*])
    try with_reducible rfl))

/-- A 32-bit word equation `some (.bits 32 x) = some (.bits 32 y)`, by the numbers. -/
macro "pword" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pread [$ts,*])
    try simp only [u32, b32, b64]
    apply congrArg some
    apply congrArg (Value.bits _)
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      Nat.reducePow, Int.reduceMod, Int.reduceToNat, Int.reducePow, Nat.cast_ofNat,
      List.getD_cons_zero, List.getD_cons_succ, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Fin.val_zero, $ts,*]
    omega))

/-- Registers `613 + j` (`j < k`) outside an overlay's keys keep their base values. -/
macro "pkeepm" : tactic =>
  `(tactic| (
    intro jj hjj
    apply PTX.V5.Cert.toRegsOver_of_fresh
    revert jj
    simp only [List.map_cons, List.map_nil]
    decide))

/-! ## The register groups in numeric form -/

section Groups
variable {Q : Params} {w : Value} {d : D} {t t' : TState}

theorem coords_iff : Coords L g t ↔
    t.regs 478 = some (u32 (ctaX L g)) ∧ t.regs 479 = some (u32 (ctaY L g)) ∧
      t.regs 480 = some (u32 (ctaZ L g)) := by
  simp only [Coords, rX, rY, rZ]

theorem request_iff : Request Q L g d t ↔
    t.regs 610 = some d.first ∧ t.regs 481 = some (lenV d) ∧ t.regs 482 = some (priorV d) ∧
    t.regs 483 = some (.bits 32 (shru (positive (addi (word (priorV d)) (-1023))) 7)) ∧
    t.regs 484 = some (.bits 32 (div128 (word (priorV d)))) ∧
    t.regs 485 = some (.bits 32 (andi (biased d) (-128))) ∧
    t.regs 636 = some (.bits 32 (shiftW Q L g)) ∧
    t.regs 486 = some (.bits 32 (numW Q L g d)) ∧
    t.regs 487 = some (.bits 32 (positive (numW Q L g d))) ∧
    t.regs 488 = some (b32 (tidOf L g % 128)) ∧ t.regs 490 = some (u32 (ctaY L g * 6)) ∧
    t.regs 40 = some (.pred (decide (tidOf L g < 32))) ∧
    t.regs 81 = some (.pred (queryOn (tidOf L g) 0 d)) ∧
    t.regs 82 = some (.pred (queryOn (tidOf L g) 1 d)) ∧
    t.regs 83 = some (.pred (queryOn (tidOf L g) 2 d)) ∧
    t.regs 84 = some (.pred (queryOn (tidOf L g) 3 d)) ∧ QPtr Q L g d t := by
  simp only [Request, rFirst, rLen, rPrior, rNbias, rPast7, rBiasOff, rShift, rNum, rLimit,
    rTid127, rHead6, rWarp0, rQry]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hq, hp⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hq 0, hq 1, hq 2, hq 3, hp⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, q0, q1, q2, q3, hp⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, hp⟩
    intro k
    fin_cases k
    · exact q0
    · exact q1
    · exact q2
    · exact q3

theorem preload_iff : Preload Q L g d t ↔
    t.regs 492 = some (b32 (preN Q L g d)) ∧ t.regs 493 = some (b32 (min 3 (preN Q L g d))) ∧
    t.regs 1912 = some (u32 (ctaX L g * 128)) ∧
    t.regs 177 = some (.pred (decide (tidOf L g % 128 = 0))) := by
  simp only [Preload, rN, rN3, rSplit128, rArrG]

theorem low64_iff :
    Low64 L g t ↔ t.regs 59 = some (.pred (decide (tidOf L g % 128 < 64))) := by
  simp only [Low64, rLow64]

theorem tail_iff : Tail Q w t ↔
    t.regs 533 = some (u32 Q.nTok) ∧ t.regs 2024 = some (b64 Q.lseBase) ∧
    t.regs 2023 = some (b64 Q.oBase) ∧ t.regs 491 = some (addBase w 256) ∧
    t.regs 199 = some (.bits 16 0) := by
  simp only [Tail, rTokens, rLse, rOut, rBase256, rZero16]

theorem final_iff : Final L t ↔ t.regs 792 = some (u32 (L.sharedBase + 212992)) := by
  simp only [Final, rFinal]

theorem mbars_iff {k : Nat} : Mbars L k t ↔ t.regs 666 = some (u32 L.sharedBase) ∧
    ∀ j : Fin 12, j.val < k → t.regs (613 + j.val) = some (u32 (L.sharedBase + mbarOff j)) := by
  simp only [Mbars, rSmem, rMbar]

/-- The registers of a group, unchanged. -/
theorem coords_keep (h : Coords L g t) (hk : ∀ r ∈ [478, 479, 480], t'.regs r = t.regs r) :
    Coords L g t' := by
  rw [coords_iff] at h ⊢
  obtain ⟨a1, a2, a3⟩ := h
  exact ⟨(hk _ (by simp)).trans a1, (hk _ (by simp)).trans a2, (hk _ (by simp)).trans a3⟩

theorem request_keep (h : Request Q L g d t) (hk : ∀ r ∈ [610, 481, 482, 483, 484, 485, 636,
    486, 487, 488, 490, 40, 81, 82, 83, 84, 489, 1951, 1952, 1953, 1954],
    t'.regs r = t.regs r) : Request Q L g d t' := by
  rw [request_iff] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ⟨q1, q2⟩⟩ := h
  refine ⟨(hk _ (by simp)).trans a1, (hk _ (by simp)).trans a2, (hk _ (by simp)).trans a3,
    (hk _ (by simp)).trans a4, (hk _ (by simp)).trans a5, (hk _ (by simp)).trans a6,
    (hk _ (by simp)).trans a7, (hk _ (by simp)).trans a8, (hk _ (by simp)).trans a9,
    (hk _ (by simp)).trans a10, (hk _ (by simp)).trans a11, (hk _ (by simp)).trans a12,
    (hk _ (by simp)).trans a13, (hk _ (by simp)).trans a14, (hk _ (by simp)).trans a15,
    (hk _ (by simp)).trans a16, ?_, fun gp => ?_⟩
  · rw [rLaneCol] at q1 ⊢
    exact (hk _ (by simp)).trans q1
  · have := q2 gp
    rw [rQPtr] at this ⊢
    refine (hk _ ?_).trans this
    have := gp.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem mbars_keep {k : Nat} (h : Mbars L k t) (hk : ∀ r ∈ [666, 613, 614, 615, 616, 617, 618,
    619, 620, 621, 622, 623, 624], t'.regs r = t.regs r) : Mbars L k t' := by
  rw [mbars_iff] at h ⊢
  obtain ⟨a1, a2⟩ := h
  refine ⟨(hk _ (by simp)).trans a1, fun j hj => (hk _ ?_).trans (a2 j hj)⟩
  have := j.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem preload_keep (h : Preload Q L g d t)
    (hk : ∀ r ∈ [492, 493, 1912, 177], t'.regs r = t.regs r) : Preload Q L g d t' := by
  rw [preload_iff] at h ⊢
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨(hk _ (by simp)).trans a1, (hk _ (by simp)).trans a2, (hk _ (by simp)).trans a3,
    (hk _ (by simp)).trans a4⟩

theorem low64_keep (h : Low64 L g t) (hk : ∀ r ∈ [59], t'.regs r = t.regs r) :
    Low64 L g t' := by
  rw [low64_iff] at h ⊢
  exact (hk _ (by simp)).trans h

theorem tail_keep (h : Tail Q w t) (hk : ∀ r ∈ [533, 2024, 2023, 491, 199],
    t'.regs r = t.regs r) : Tail Q w t' := by
  rw [tail_iff] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  exact ⟨(hk _ (by simp)).trans a1, (hk _ (by simp)).trans a2, (hk _ (by simp)).trans a3,
    (hk _ (by simp)).trans a4, (hk _ (by simp)).trans a5⟩

theorem final_keep (h : Final L t) (hk : ∀ r ∈ [792], t'.regs r = t.regs r) : Final L t' := by
  rw [final_iff] at h ⊢
  exact (hk _ (by simp)).trans h

/-- Mbarrier `k` joins the first `k`. -/
theorem mbars_succ {k : Nat} (hk : k < 12) (h : k ≠ 0 → Mbars L k t)
    (hs : t'.regs 666 = some (u32 L.sharedBase))
    (hnew : t'.regs (613 + k) = some (u32 (L.sharedBase + mbarOff ⟨k, hk⟩)))
    (hold : ∀ j, j < k → t'.regs (613 + j) = t.regs (613 + j)) : Mbars L (k + 1) t' := by
  rw [mbars_iff]
  refine ⟨hs, fun j hj => ?_⟩
  by_cases hjk : j.val < k
  · have hm : Mbars L k t := h (by omega)
    rw [mbars_iff] at hm
    exact (hold _ hjk).trans (hm.2 j hjk)
  · have : j = ⟨k, hk⟩ := Fin.ext (by simp; omega)
    subst this
    exact hnew

end Groups

/-- Registers outside an overlay's keys keep their base values. -/
macro "pkeep" : tactic =>
  `(tactic| (
    intro r hr
    apply PTX.V5.Cert.toRegsOver_of_fresh
    revert r
    simp only [List.map_cons, List.map_nil]
    decide))

/-! ## Tactics -/

/-- One step of a walk over a certified path: a known local instruction runs by Core's rule, a
guarded one whose guard is false is skipped, and any other instruction that writes one register
faults or continues with an unknown value in it. -/
macro "pwalk_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | (apply walk_cons
       · rfl
       · decide
       · first
          | (apply PTX.V5.Cert.execInstr_unguarded rfl rfl
             rw [PTX.V5.Core.execLocalA_nil]
             pcc_local_eval_sym [$ts,*]
             done)
          | (apply PTX.V5.Cert.execInstr_guarded_skip_mk
             pcc_read_eval [$ts,*]
             done)
          | (apply PTX.V5.Cert.execInstr_guarded_take rfl
             · pcc_read_eval [$ts,*]
               done
             · rfl
             · rw [PTX.V5.Core.execLocalA_nil]
               pcc_local_eval_sym [$ts,*]
               done))
    | (apply walk_write
       · rfl
       · decide
       · rfl
       · rfl
       · intro u1 hu1
         first
           | exact local_int_shape rfl rfl rfl hu1
           | exact local_move_shape rfl rfl (by simp) hu1
       intro v
       simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk, PTX.next,
         PTX.setReg, PTX.V5.Cert.update_toRegsOver, PTX.V5.Cert.toRegsOver_insReg,
         Nat.reduceAdd]))

/-- Walk a whole certified path. -/
macro "pwalk" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (repeat pwalk_step [$ts,*]))

/-! ## Reads and arithmetic of loaded values -/

theorem readBits_bitsOf {t : TState} {r w : Nat} {v : Value} {x : BitVec 64}
    (hr : t.regs r = some v) (hv : bitsOf v = some x) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [bitsOf, Option.some.injEq] at hv
    subst hv
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [bitsOf] at hv
  | policy => simp [bitsOf, Value.bitPattern] at hv
  | _ =>
    simp only [bitsOf] at hv
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

theorem readBits_bitsOf_none {t : TState} {r w : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : bitsOf v = none) : ∃ f, readBits L g t w (.reg r) = .error f := by
  cases v with
  | bits => simp [bitsOf] at hv
  | ptr => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | policy => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | _ =>
    simp only [bitsOf, Option.map_eq_none_iff] at hv
    refine ⟨.typeMismatch, ?_⟩
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hv]
    rfl

theorem readBits_eq {t : TState} {r w : Nat} {v : Value} {y : BitVec 64}
    (hv : t.regs r = some v) (hy : readBits L g t w (.reg r) = .ok y) :
    y = truncBits w ((bitsOf v).getD 0) := by
  cases hx : bitsOf v with
  | none =>
    obtain ⟨f, hf⟩ := readBits_bitsOf_none (w := w) (L := L) (g := g) hv hx
    rw [hy] at hf
    cases hf
  | some x =>
    rw [readBits_bitsOf hv hx] at hy
    exact (Except.ok.inj hy).symm

private theorem offset_ok {pw gen sp off delta v}
    (he : offsetPointer 32 (.ptr pw gen sp off) delta = .ok v) :
    v = .ptr 32 gen sp (BitVec.ofInt 64 ((off.toNat : Int) + delta)) := by
  cases sp <;> simp only [offsetPointer, bind, Except.bind, pure, Except.pure] at he
  all_goals (split_ifs at he; cases he; rfl)

/-- A successful `sub.s32 d, a, b` keeps the left pointer's tag; the right operand supplies a
32-bit pattern. -/
theorem sub_result {t u : TState} {d a b : Nat} {va vb : Value}
    (hx : t.regs a = some va) (hy : t.regs b = some vb)
    (he : execInt L g t ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩ = .ok u) :
    u = PTX.next (setReg t d (subValue va vb)) ∧ (bitsOf vb).isSome := by
  have hv : readValue L g t 32 (.reg a) = .ok va := by simp [readValue, readReg, hx]; rfl
  cases bys : readBits L g t 32 (.reg b) with
  | error f =>
    cases va with
    | ptr pw gen sp off =>
      cases sp <;> simp only [execInt, DType.width, hv, bind, Except.bind, bys] at he
      all_goals repeat' split at he
      all_goals contradiction
    | _ =>
      all_goals simp only [execInt, DType.width, hv, bind, Except.bind, bys] at he
      all_goals split at he <;> contradiction
  | ok byv =>
    have eq := readBits_eq hy bys
    have bits : (bitsOf vb).isSome := by
      cases h : bitsOf vb with
      | none =>
        obtain ⟨f, hf⟩ := readBits_bitsOf_none (w := 32) (L := L) (g := g) hy h
        rw [bys] at hf
        contradiction
      | some => rfl
    refine ⟨?_, bits⟩
    cases va with
    | ptr pw gen sp off =>
      obtain ⟨f, err⟩ := readBits_bitsOf_none (w := 32) (L := L) (g := g) hx rfl
      cases sp <;> simp only [execInt, DType.width, hv, bind, Except.bind, bys, eq, err,
        pure, Except.pure] at he
      all_goals repeat' split at he
      all_goals first | contradiction | (rename_i hptr; rw [offset_ok hptr] at he
                                         ; simpa only [subValue, word, sub_eq_add_neg] using
                                             (Except.ok.inj he).symm)
    | _ =>
      all_goals
        cases ax : readBits L g t 32 (.reg a) <;>
          simp only [execInt, DType.width, hv, bind, Except.bind, bys, eq, ax, pure,
            Except.pure] at he
        · contradiction
        · rw [readBits_eq hx ax] at he
          simpa only [subValue, sub32, r32, word, truncBits_idem] using (Except.ok.inj he).symm

/-- `add.s32 d, a, b` on a loaded value with a bit pattern and an integer operand. -/
theorem add_word {t : TState} {d a wb : Nat} {b : Opnd} {va : Value} {x y y0 : BitVec 64}
    (ha : t.regs a = some va) (hx : bitsOf va = some x)
    (hb : readValue L g t 32 b = .ok (.bits wb y0)) (hby : readBits L g t 32 b = .ok y) :
    execInt L g t ⟨.add, .int .s 32, false, [some d], [.reg a, b]⟩ =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (truncBits 32 x + y))))) := by
  have hva : readValue L g t 32 (.reg a) = .ok va := by simp [readValue, readReg, ha]; rfl
  have hra := readBits_bitsOf (L := L) (g := g) (w := 32) ha hx
  cases va with
  | ptr => simp [bitsOf] at hx
  | _ =>
    simp only [execInt, DType.width, hva, hb, hra, hby, bind, Except.bind, pure, Except.pure]

/-- `add.s32 d, a, imm` on a pointer leaves a pointer. -/
theorem add_ptr {t u : TState} {d a : Nat} {k : Int} {pw : Nat} {gen : Bool} {sp : PtrTarget}
    {off : BitVec 64} (ha : t.regs a = some (.ptr pw gen sp off))
    (he : execInt L g t ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩ = .ok u) :
    ∃ q, u = PTX.next (setReg t d (.ptr 32 gen sp q)) := by
  have hva : readValue L g t 32 (.reg a) = .ok (.ptr pw gen sp off) := by
    simp [readValue, readReg, ha]; rfl
  have hvb : readValue L g t 32 (.imm k) = .ok (.bits 32 (i32 k)) := rfl
  have hbb : readBits L g t 32 (.imm k) = .ok (i32 k) := rfl
  obtain ⟨f, err⟩ := readBits_bitsOf_none (w := 32) (L := L) (g := g) ha rfl
  cases sp <;> simp only [execInt, DType.width, hva, hvb, hbb, err, bind, Except.bind, pure,
    Except.pure] at he
  all_goals repeat' split at he
  all_goals first | contradiction |
    (rename_i h; rw [offset_ok h] at he; exact ⟨_, (Except.ok.inj he).symm⟩)

/-- An integer instruction reading a pointer as bits faults. -/
theorem readBits_ptr {t : TState} {r w pw : Nat} {gen : Bool} {sp : PtrTarget} {off : BitVec 64}
    (hr : t.regs r = some (.ptr pw gen sp off)) : ∃ f, readBits L g t w (.reg r) = .error f :=
  readBits_bitsOf_none hr rfl

/-- `add.s32 d, w, δ` on the TMEM base word: a pointer moves, a pattern adds. -/
theorem add_base {t u : TState} {d r δ : Nat} {v : Value} (hr : t.regs r = some v)
    (hδ : δ < 2 ^ 31)
    (he : execInt L g t ⟨.add, .int .s 32, false, [some d], [.reg r, .imm δ]⟩ = .ok u) :
    u = PTX.next (setReg t d (addBase v δ)) := by
  have hva : readValue L g t 32 (.reg r) = .ok v := by simp [readValue, readReg, hr]; rfl
  have hvb : readValue L g t 32 (.imm δ) = .ok (.bits 32 (i32 δ)) := rfl
  have hbb : readBits L g t 32 (.imm δ) = .ok (i32 δ) := rfl
  have hi : i32 (δ : Int) = BitVec.ofNat 64 δ := by
    apply BitVec.eq_of_toNat_eq
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  have hs : toSigned 32 (BitVec.ofNat 64 δ) = δ := by
    have h1 : (BitVec.ofNat 64 δ).toNat = δ := by simp only [BitVec.toNat_ofNat]; omega
    simp only [toSigned, h1]
    have h2 : δ % 4294967296 = δ := by omega
    have h3 : δ < 2147483648 := by omega
    simp only [Nat.reduceSub, Nat.reducePow, h2, h3, ↓reduceIte]
  cases v with
  | ptr pw gen sp off =>
    obtain ⟨f, err⟩ := readBits_bitsOf_none (w := 32) (L := L) (g := g) hr rfl
    cases sp <;> simp only [execInt, DType.width, hva, hvb, hbb, err, hi, hs, bind, Except.bind,
      pure, Except.pure] at he
    all_goals repeat' split at he
    all_goals first | contradiction |
      (rename_i h; rw [offset_ok h] at he; simp only [addBase]; exact (Except.ok.inj he).symm)
  | _ =>
    cases hx : readBits L g t 32 (.reg r) with
    | error f =>
      simp only [execInt, DType.width, hva, hvb, hx, bind, Except.bind] at he
      cases he
    | ok x =>
      have heq := readBits_eq hr hx
      simp only [execInt, DType.width, hva, hvb, hbb, hx, hi, bind, Except.bind, pure,
        Except.pure] at he
      rw [← Except.ok.inj he, heq]
      simp only [addBase, b32, word]
      congr 3
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega


/-! ## Determined local steps -/

section Det
variable {L : Launch} {g : Nat}

theorem bitsFrom_congr {w : Nat} {f f' : Nat → Bool} (h : ∀ i < w, f i = f' i) :
    bitsFrom w f = bitsFrom w f' := by
  unfold bitsFrom
  have : ∀ l : List Nat, (∀ j ∈ l, f j = f' j) →
      l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) 0 =
        l.foldr (fun j acc => if f' j then acc + 2 ^ j else acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldr_cons]
      rw [hl j (by simp), ih (fun k hk => hl k (by simp [hk]))]
  exact this _ (fun j hj => h j (List.mem_range.mp hj))

theorem bfe_tid (x : Nat) : bfeBits .u 32 x 3 4 = x / 8 % 16 := by
  have h1 : bfeBits .u 32 x 3 4 = bfeBits .u 32 (x % 128) 3 4 := by
    unfold bfeBits
    apply bitsFrom_congr
    intro i hi
    split
    · rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
      simp only [show 3 + i < 7 by omega, decide_true, Bool.true_and]
    · rfl
  have h2 : ∀ y < 128, bfeBits .u 32 y 3 4 = y / 8 % 16 := by decide +kernel
  rw [h1, h2 _ (Nat.mod_lt _ (by decide))]
  omega
theorem exec_bfe {t : TState} {d a n : Nat} (ha : t.regs a = some (b32 n)) (hn : n < 2 ^ 32)
    (hbfe : ∀ x, bfeBits .u 32 x 3 4 = x / 8 % 16) :
    execLocal L g t (.int ⟨.bfe, .int .u 32, false, [some d], [.reg a, .imm 3, .imm 4]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 (n / 8 % 16))))) := by
  have hrule : (Op.int ⟨.bfe, .int .u 32, false, [some d], [.reg a, .imm 3, .imm 4]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, intResult, DType.intLanes?, readBits, readReg, ha, b32,
    bind, Except.bind, pure, Except.pure, DType.width]
  rw [show (truncBits 32 (BitVec.ofInt 64 3)).toNat % 256 = 3 from rfl,
    show (truncBits 32 (BitVec.ofInt 64 4)).toNat % 256 = 4 from rfl, hbfe]
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem exec_div {t u : TState} {d a b n : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits 32 x)) (hb : t.regs b = some (b32 n))
    (he : execLocal L g t (.int ⟨.div, .int .s 32, false, [some d], [.reg a, .reg b]⟩) = .ok u) :
    u = PTX.next (setReg t d (.bits 32 (intBits 32 ((intOf .s 32 (truncBits 32 x)).tdiv
      (intOf .s 32 (truncBits 32 (BitVec.ofNat 64 n))))))) := by
  have hrule : (Op.int ⟨.div, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, intResult, DType.intLanes?, readBits, readReg, ha, hb, b32,
    bind, Except.bind, pure, Except.pure, DType.width] at he
  cases hD : intDiv .s 32 (truncBits 32 x) (truncBits 32 (BitVec.ofNat 64 n)) with
  | error f => simp [hD] at he
  | ok q =>
    simp only [hD, Except.ok.injEq] at he
    subst he
    simp only [intDiv, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind,
      Except.bind] at hD
    split_ifs at hD
    cases hD
    rfl

/-- A local step whose continuation is determined. -/
theorem walk_det {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u : TState}
    {P : TState → Prop} (R : TState) (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true)
    (hdet : ∀ u1, execLocal L g u op = .ok u1 → u1 = R) (hr : Walk L g rest R P) :
    Walk L g ((pc, ⟨none, op⟩) :: rest) u P :=
  walk_local hpc hp hf hloc fun u1 hu => hdet u1 hu ▸ hr

/-- A successful `sub.s32` on a left operand other than a pointer reads its bit pattern. -/
theorem sub_bits {t u : TState} {d a b : Nat} {va : Value}
    (hx : t.regs a = some va) (hnp : ∀ pw gen sp off, va ≠ .ptr pw gen sp off)
    (he : execInt L g t ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩ = .ok u) :
    (bitsOf va).isSome := by
  cases h : bitsOf va with
  | some => rfl
  | none =>
    exfalso
    obtain ⟨f, err⟩ := readBits_bitsOf_none (w := 32) (L := L) (g := g) hx h
    have hv : readValue L g t 32 (.reg a) = .ok va := by simp [readValue, readReg, hx]; rfl
    cases va with
    | ptr => exact hnp _ _ _ _ rfl
    | _ => simp only [execInt, DType.width, hv, bind, Except.bind, err, reduceCtorEq] at he

/-- A `sub.s32` step: it faults, or writes `subValue` of its operands, the right one with a
bit pattern. -/
theorem walk_sub {pc d a b : Nat} {rest : List (Nat × Instr)} {u : TState}
    {P : TState → Prop} {va vb : Value} (hpc : u.pc = pc)
    (hp : plainU pc ⟨none, .int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩⟩ = true)
    (hf : u.fault = none) (ha : u.regs a = some va) (hb : u.regs b = some vb)
    (hr : (bitsOf vb).isSome → ((∀ pw gen sp off, va ≠ .ptr pw gen sp off) →
      (bitsOf va).isSome) → Walk L g rest (PTX.next (setReg u d (subValue va vb))) P) :
    Walk L g ((pc, ⟨none, .int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩⟩) :: rest)
      u P :=
  walk_local hpc hp hf rfl fun u1 hu => by
    have hrule : (Op.int ⟨.sub, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
        some .threadInt := rfl
    simp only [execLocal, hrule] at hu
    have hs := fun hnp => sub_bits ha hnp hu
    obtain ⟨rfl, hb'⟩ := sub_result ha hb hu
    exact hr hb' hs

/-- An `add.s32 d, a, imm` step on a register with a bit pattern. -/
theorem walk_addi {pc d a : Nat} {k : Int} {rest : List (Nat × Instr)} {u : TState}
    {P : TState → Prop} {va : Value} {x : BitVec 64} (hpc : u.pc = pc)
    (hp : plainU pc ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩⟩ = true)
    (hf : u.fault = none) (ha : u.regs a = some va) (hx : bitsOf va = some x)
    (hr : Walk L g rest (PTX.next (setReg u d (.bits 32 (truncBits 32 (truncBits 32 x +
      i32 k))))) P) :
    Walk L g ((pc, ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩⟩) :: rest)
      u P :=
  walk_local hpc hp hf rfl fun u1 hu => by
    have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
        some .threadInt := rfl
    simp only [execLocal, hrule] at hu
    rw [add_word (wb := 32) (y0 := i32 k) ha hx rfl rfl] at hu
    cases hu
    exact hr


/-- `max.s32 d, a, imm` on a register holding bits (proved by rewriting: the kernel must not
evaluate the `IntOp` equality of `execInt`'s min/max arm). -/
theorem exec_max {t : TState} {d a : Nat} {w : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w x)) :
    execLocal L g t (.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (if compare .gt .s 32 (truncBits 32 x) (i32 k)
        then truncBits 32 x else i32 k)))) := by
  have hrule : (Op.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, beq_self_eq_true, ↓reduceIte, DType.kind?]

/-- An overlay of keys in `W` leaves the registers outside `W`. -/
theorem over_frame {m : List (Nat × Value)} {base : Nat → Option Value} {W : List Nat}
    (h : (m.map Prod.fst).all (fun k => decide (k ∈ W)) = true) :
    ∀ r, r ∉ W → toRegsOver m base r = base r := by
  intro r hr
  apply toRegsOver_of_fresh
  rw [freshFrom_iff]
  intro hm
  exact hr (by simpa using List.all_eq_true.mp h r hm)

theorem trunc0 : truncBits 32 (BitVec.ofInt 64 0) = 0 := rfl

theorem regs_over' (regs : Nat → Option Value) : regs = toRegsOver [] regs := rfl

/-- `r32` of a `u32` word. -/
theorem trunc_u32 (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 (n % 2 ^ 32)) = truncBits 32 (BitVec.ofNat 64 n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

end Det

/-- Normalize a written state into overlay form. -/
macro "pnorm" : tactic =>
  `(tactic| simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk, PTX.next,
    PTX.setReg, PTX.V5.Cert.update_toRegsOver, PTX.V5.Cert.toRegsOver_insReg, Nat.reduceAdd])

/-- A frame through an overlay: `∀ r, r ∉ W → toRegsOver m base r = base r`. -/
macro "pfr" : tactic =>
  `(tactic| exact fun r hr => (over_frame (by decide) r hr).trans rfl)


/-! ## Evaluations of single instructions -/

section Ex
variable {L : Launch} {g : Nat}

theorem ex_addi {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (addi x k)))) := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, bind, Except.bind,
    pure, Except.pure, DType.width]

theorem ex_add {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (add32 x y)))) := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, hb, bind, Except.bind,
    pure, Except.pure, DType.width]

theorem ex_shrs {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.shr, .int .s 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (shrs x k)))) := by
  have hrule : (Op.int ⟨.shr, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind,
    pure, Except.pure, DType.width, DType.kind?]
  rfl

theorem ex_shru {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.shr, .int .u 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (shru x k)))) := by
  have hrule : (Op.int ⟨.shr, .int .u 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind,
    pure, Except.pure, DType.width, DType.kind?]
  rfl

theorem ex_andi {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (andi x k)))) := by
  have hrule : (Op.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind,
    pure, Except.pure, DType.width, Nat.reduceEqDiff, ↓reduceIte]

theorem ex_not {t : TState} {d a w' : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.not, .int .b 32, false, [some d], [.reg a]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (not32 x)))) := by
  have hrule : (Op.int ⟨.not, .int .b 32, false, [some d], [.reg a]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind,
    pure, Except.pure, DType.width, Nat.reduceEqDiff, ↓reduceIte]

theorem ex_pos {t : TState} {d a w' : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm 0]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (positive x)))) := by
  rw [exec_max ha]
  simp only [positive, scmpi, r32, trunc0]

/-! ## Signed wide products -/

theorem toSigned32_ofNat (a : Nat) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) =
      if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
      else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32 := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat]
  have h1 : a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod_of_dvd a (by decide)
  have h2 : a % 2 ^ 32 % 2 ^ 64 = a % 2 ^ 32 := Nat.mod_eq_of_lt (by
    have := Nat.mod_lt a (show 0 < 2 ^ 32 by decide); omega)
  have h3 : a % 2 ^ 32 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod _ _
  simp only [h1, h2, h3]

theorem toSigned64_ofNat (c : Nat) :
    toSigned 64 (truncBits 64 (BitVec.ofNat 64 c)) =
      if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
      else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64 := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat]
  have h1 : c % 2 ^ 64 % 2 ^ 64 = c % 2 ^ 64 := Nat.mod_mod _ _
  simp only [h1]

theorem madwide_s32 (a b c : Nat) :
    intBits 64 (intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 b)) +
      intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 ((sx a * sx b + c) % 2 ^ 64) := by
  simp only [intBits, intOf, ite_true]
  rw [toSigned32_ofNat, toSigned32_ofNat, toSigned64_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have ha : ((sx a : Nat) : Int) % 2 ^ 64 =
      (if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
        else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32) % 2 ^ 64 := by
    unfold sx
    split_ifs <;> push_cast <;> omega
  have hb : ((sx b : Nat) : Int) % 2 ^ 64 =
      (if b % 2 ^ 32 < 2 ^ 31 then ((b % 2 ^ 32 : Nat) : Int)
        else ((b % 2 ^ 32 : Nat) : Int) - 2 ^ 32) % 2 ^ 64 := by
    unfold sx
    split_ifs <;> push_cast <;> omega
  have hc : (c : Int) % 2 ^ 64 =
      (if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
        else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64) % 2 ^ 64 := by
    split_ifs <;> omega
  generalize (if a % 2 ^ 32 < 2 ^ 31 then ((a % 2 ^ 32 : Nat) : Int)
      else ((a % 2 ^ 32 : Nat) : Int) - 2 ^ 32) = sa at *
  generalize (if b % 2 ^ 32 < 2 ^ 31 then ((b % 2 ^ 32 : Nat) : Int)
      else ((b % 2 ^ 32 : Nat) : Int) - 2 ^ 32) = sb at *
  generalize (if c % 2 ^ 64 < 2 ^ 63 then ((c % 2 ^ 64 : Nat) : Int)
      else ((c % 2 ^ 64 : Nat) : Int) - 2 ^ 64) = sc at *
  have h : Int.ModEq (2 ^ 64) (sa * sb + sc) ((sx a : Int) * (sx b : Int) + (c : Int)) :=
    Int.ModEq.add (Int.ModEq.mul ha.symm hb.symm) hc.symm
  have h' : (sa * sb + sc) % ((2 ^ 64 : Nat) : Int) =
      (((sx a * sx b + c) % 2 ^ 64 : Nat) : Int) := by
    push_cast
    exact h
  rw [h', Int.toNat_natCast]
  simp

theorem sx_small {b : Nat} (hb : b < 2 ^ 31) : sx b = b := by
  have h1 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
  have h2 : b / 2 ^ 31 = 0 := by omega
  unfold sx
  rw [h1, h2]
  simp

theorem sx_mod (n : Nat) : sx (n % 2 ^ 32) = sx n := by
  unfold sx; simp

theorem sx_mod2_64 (n : Nat) : sx (n % 2 ^ 64) = sx n := by
  unfold sx
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem sx_mod64 (n : Nat) : sx (n % 2 ^ 32 % 2 ^ 64) = sx n := by
  rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt n (show 0 < 2 ^ 32 by decide); omega), sx_mod]

theorem mullo32 (a b : Nat) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) * truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a * b % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul]
  have h1 : ∀ x : Nat, x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := fun x =>
    Nat.mod_mod_of_dvd x (by decide)
  have h2 : ∀ x : Nat, x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := fun x => Nat.mod_eq_of_lt (by
    have := Nat.mod_lt x (show 0 < 2 ^ 32 by decide); omega)
  rw [h1, h1, h2, h2, h1, h2, ← Nat.mul_mod, h2]

theorem ex_madws {t : TState} {d a c w1 w2 C k : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w1 x))
    (hc : t.regs c = some (.bits w2 (BitVec.ofNat 64 C))) (hk : k < 2 ^ 31) :
    execLocal L g t (.int ⟨.mad .wide, .int .s 32, false, [some d], [.reg a, .imm k, .reg c]⟩) =
      .ok (PTX.next (setReg t d (b64 (sx x.toNat * k + C)))) := by
  have hrule : (Op.int ⟨.mad .wide, .int .s 32, false, [some d],
      [.reg a, .imm k, .reg c]⟩).rule = some .threadInt := rfl
  have hk' : truncBits 32 (BitVec.ofInt 64 (k : Int)) = truncBits 32 (BitVec.ofNat 64 k) := by
    rw [BitVec.ofInt_natCast]
  have hx : x = BitVec.ofNat 64 x.toNat := by simp
  rw [hx] at ha
  simp only [execLocal, execInt, intResult, DType.intLanes?, readBits, readReg, ha, hc, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, Nat.reduceMul, hk', madwide_s32,
    sx_small hk, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp

theorem ex_mullo {t : TState} {d a c w1 w2 A C : Nat}
    (ha : t.regs a = some (.bits w1 (BitVec.ofNat 64 A)))
    (hc : t.regs c = some (.bits w2 (BitVec.ofNat 64 C))) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .reg c]⟩) =
      .ok (PTX.next (setReg t d (u32 (A * C)))) := by
  have hrule : (Op.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .reg c]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, execInt, readBits, readReg, ha, hc, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, mullo32, u32, b32]

theorem ex_and1 {t u : TState} {d a : Nat} {v : Value} (ha : t.regs a = some v)
    (h : execLocal L g t (.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm 1]⟩) = .ok u) :
    u = PTX.next (setReg t d (u32 ((word v).toNat % 2))) := by
  have hrule : (Op.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm 1]⟩).rule =
      some .threadInt := rfl
  cases hx : bitsOf v with
  | none =>
    obtain ⟨f, hf⟩ := readBits_bitsOf_none (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, hf, bind, Except.bind, DType.width,
      Nat.reduceEqDiff, ↓reduceIte, reduceCtorEq] at h
  | some x =>
    have hr := readBits_bitsOf (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, DType.width, Nat.reduceEqDiff, ↓reduceIte] at h
    simp only [hr, bind, Except.bind] at h
    simp only [readBits, pure, Except.pure, Except.ok.injEq] at h
    subst h
    congr 3
    simp only [word, hx, Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    rw [show (1 % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 32 % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]
    omega

theorem ex_add64i {t : TState} {d a w1 A k : Nat}
    (ha : t.regs a = some (.bits w1 (BitVec.ofNat 64 A))) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (b64 (A + k)))) := by
  have hrule : (Op.int ⟨.add, .int .s 64, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, bind,
    Except.bind, pure, Except.pure, DType.width, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofInt_natCast]
  omega

set_option linter.unusedSimpArgs false in
theorem ex_add_bits {t : TState} {d a b w2 : Nat} {v : Value} {x y : BitVec 64}
    (ha : t.regs a = some v) (hv : bitsOf v = some x) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (add32 x y)))) := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hr := readBits_bitsOf (L := L) (g := g) (w := 32) ha hv
  cases v with
  | bits w' x' =>
    simp only [bitsOf, Option.some.injEq] at hv
    subst hv
    exact ex_add ha hb
  | ptr => simp [bitsOf] at hv
  | _ =>
    simp only [execLocal, hrule, execInt, readValue, readReg, ha, hb, bind, Except.bind, pure,
      Except.pure, DType.width]
    simp only [hr]
    simp [readBits, readReg, hb, pure, Except.pure, bind, Except.bind]

set_option linter.unusedSimpArgs false in
theorem mulwide_s32 (a b : Nat) :
    truncBits 64 (BitVec.ofInt 64 (toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 b)))) =
      BitVec.ofNat 64 ((sx a * sx b) % 2 ^ 64) := by
  have h := madwide_s32 a b 0
  have z : intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 0)) = 0 := by
    simp [intOf, toSigned, truncBits]
  rw [z] at h
  simpa [intBits, intOf] using h

set_option linter.unusedSimpArgs false in
theorem ex_mulws {t : TState} {d a c w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hc : t.regs c = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.mul .wide, .int .s 32, false, [some d], [.reg a, .reg c]⟩) =
      .ok (PTX.next (setReg t d (b64 (sx x.toNat * sx y.toNat)))) := by
  have hrule : (Op.int ⟨.mul .wide, .int .s 32, false, [some d], [.reg a, .reg c]⟩).rule =
      some .threadInt := rfl
  have hx : x = BitVec.ofNat 64 x.toNat := by simp
  have hy : y = BitVec.ofNat 64 y.toNat := by simp
  rw [hx] at ha; rw [hy] at hc
  simp only [execLocal, execInt, readBits, readReg, ha, hc, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, Nat.reduceMul]
  simp only [DType.kind?, beq_self_eq_true, ↓reduceIte, mulwide_s32, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp

set_option linter.unusedSimpArgs false in
theorem ex_add64 {t : TState} {d a b w1 w2 A B : Nat}
    (ha : t.regs a = some (.bits w1 (BitVec.ofNat 64 A)))
    (hb : t.regs b = some (.bits w2 (BitVec.ofNat 64 B))) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (b64 (A + B)))) := by
  have hrule : (Op.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readValue, readBits, readReg, ha, hb, bind,
    Except.bind, pure, Except.pure, DType.width, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option linter.unusedSimpArgs false in
theorem ex_shl64_1 {t : TState} {d a w1 A : Nat}
    (ha : t.regs a = some (.bits w1 (BitVec.ofNat 64 A))) :
    execLocal L g t (.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b64 (2 * A)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm 1]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind,
    Except.bind, pure, Except.pure, DType.width, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  simp
  omega

set_option linter.unusedSimpArgs false in
theorem ex_madwu {t : TState} {d a c w1 w2 C k : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w1 x))
    (hc : t.regs c = some (.bits w2 (BitVec.ofNat 64 C))) (hk : k < 2 ^ 32) :
    execLocal L g t (.int ⟨.mad .wide, .int .u 32, false, [some d], [.reg a, .imm k, .reg c]⟩) =
      .ok (PTX.next (setReg t d (b64 ((truncBits 32 x).toNat * k + C)))) := by
  have hrule : (Op.int ⟨.mad .wide, .int .u 32, false, [some d],
      [.reg a, .imm k, .reg c]⟩).rule = some .threadInt := rfl
  simp only [execLocal, execInt, intResult, DType.intLanes?, readBits, readReg, ha, hc, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, Nat.reduceMul, b64]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp [intBits, intOf, truncBits, BitVec.toNat_ofInt]
  have hk' : ((k : Int) % 4294967296) = k := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hk']
  have h1 : x.toNat % 4294967296 % 18446744073709551616 = x.toNat % 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1]
  norm_cast
  rw [Int.toNat_natCast, Nat.mod_mod]

theorem ex_mulwu {t : TState} {d a w1 A k : Nat}
    (ha : t.regs a = some (.bits w1 (BitVec.ofNat 64 A))) (hk : k < 2 ^ 32) :
    execLocal L g t (.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (b64 (A % 2 ^ 32 * k)))) := by
  have hrule : (Op.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, execInt, readBits, readReg, ha, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, Nat.reduceMul, b64]
  simp only [DType.kind?, show (some IType.u == some IType.s) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]
  rw [Nat.mod_eq_of_lt (show k < 4294967296 from hk)]

/-- A local step whose continuation is the given evaluation. -/
theorem walk_ev {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {u R : TState}
    {P : TState → Prop} (hpc : u.pc = pc) (hp : plainU pc ⟨none, op⟩ = true)
    (hf : u.fault = none) (hloc : op.isLocal = true) (he : execLocal L g u op = .ok R)
    (hr : Walk L g rest R P) : Walk L g ((pc, ⟨none, op⟩) :: rest) u P :=
  walk_det R hpc hp hf hloc (fun u1 hu => by rw [he] at hu; exact (Except.ok.inj hu).symm) hr

set_option hygiene false in
local macro "pex" : tactic => `(tactic| (
  simp only [execLocal, execInt, execCvt, readValue, readBits, readReg, readPred, ha, hrule, bind,
    Except.bind, pure, Except.pure, DType.width, DType.kind?, Nat.reduceEqDiff, ↓reduceIte,
    reduceCtorEq, beq_iff_eq, Option.some.injEq, Bool.false_eq_true]
  try rfl))

set_option hygiene false in
local macro "pex2" : tactic => `(tactic| (
  simp only [execLocal, execInt, execCvt, readValue, readBits, readReg, readPred, ha, hb, hrule,
    bind, Except.bind, pure, Except.pure, DType.width, DType.kind?, Nat.reduceEqDiff, ↓reduceIte,
    reduceCtorEq, beq_iff_eq, Option.some.injEq, Bool.false_eq_true]
  try rfl))

theorem ex_ori {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.or, .int .b 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 x ||| i32 k)))) := by
  have hrule : (Op.int ⟨.or, .int .b 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

theorem ex_or16 {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.or, .int .b 16, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 16 (truncBits 16 x |||
        truncBits 16 (BitVec.ofInt 64 k))))) := by
  have hrule : (Op.int ⟨.or, .int .b 16, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

theorem ex_cvt16 {t : TState} {d a w' : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.cvt ⟨.int .u 16, .int .u 32, none, false, false, false, false, false, false,
      false, d, .same, [.reg a]⟩) =
      .ok (PTX.next (setReg t d (.bits 16 (truncBits 16 (truncBits 32 x))))) := by
  have hrule : (Op.cvt ⟨.int .u 16, .int .u 32, none, false, false, false, false, false, false,
      false, d, .same, [.reg a]⟩).rule = some .threadCvt := rfl
  pex

theorem ex_cvt32 {t : TState} {d a w' : Nat} {x : BitVec 64}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.cvt ⟨.int .u 32, .int .u 16, none, false, false, false, false, false, false,
      false, d, .same, [.reg a]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (truncBits 16 x))))) := by
  have hrule : (Op.cvt ⟨.int .u 32, .int .u 16, none, false, false, false, false, false, false,
      false, d, .same, [.reg a]⟩).rule = some .threadCvt := rfl
  pex

theorem ex_setltu {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.pred (compare .lt .u 32 (truncBits 32 x) (i32 k))))) := by
  have hrule : (Op.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

theorem ex_seteq {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.pred (compare .eq .b 32 (truncBits 32 x) (i32 k))))) := by
  have hrule : (Op.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

theorem ex_setgt {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.setp .gt none, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d
        (.pred (compare .gt .s 32 (truncBits 32 x) (truncBits 32 y))))) := by
  have hrule : (Op.int ⟨.setp .gt none, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  pex2

theorem ex_andp {t : TState} {d a b : Nat} {p q : Bool}
    (ha : t.regs a = some (.pred p)) (hb : t.regs b = some (.pred q)) :
    execLocal L g t (.int ⟨.and, .pred, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.pred (p && q)))) := by
  have hrule : (Op.int ⟨.and, .pred, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  pex2

theorem ex_mulhi16 {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.mul .hi, .int .u 16, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 16 (truncBits 16 (BitVec.ofInt 64
        ((((truncBits 16 x).toNat * (truncBits 16 (BitVec.ofInt 64 k)).toNat : Nat) : Int) /
          2 ^ 16)))))) := by
  have hrule : (Op.int ⟨.mul .hi, .int .u 16, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

theorem ex_mul6 {t : TState} {d a w' : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w' x)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (truncBits 32 x * i32 k))))) := by
  have hrule : (Op.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  pex

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem local_cvt_shape {t u : TState} {c : CvtInstr}
    (hr : (Op.cvt c).rule = some .threadCvt) (h : execLocal L g t (.cvt c) = .ok u) :
    ∃ v, u = PTX.next (setReg t c.d v) := by
  simp only [execLocal, hr] at h
  unfold execCvt at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h; done))
  all_goals (try contradiction)
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | (cases h; done)
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | (exfalso; simp_all)

end Ex

/-- One step by an evaluation lemma, then the overlay form. -/
macro "pex_step" e:term : tactic =>
  `(tactic| (refine walk_ev rfl (by decide) rfl rfl $e ?_; pnorm))

/-- One step that writes an unknown value into its single destination. -/
macro "pwr" : tactic =>
  `(tactic| (
    apply walk_write rfl (by decide) rfl rfl
    · intro u1 hu1
      first
        | exact local_int_shape rfl rfl rfl hu1
        | exact local_move_shape rfl rfl (by simp) hu1
        | exact local_cvt_shape rfl hu1
    intro v
    pnorm))

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

/-! ## Ref.PrologueV5Ld -/

section

public section

/-! # The prologue's V5 steps: the entry, the three request loads and the fence

The entry (`Site.sMax`, pc 27) computes the CTA coordinates; the fence after the mbarrier
initializations (`Site.fnc0`, pc 179) precedes the gate's barrier. The data warps read
`cu_seqlens_q[req]` (pc 34, `Site.ld 0`), `cu_seqlens_q[req + 1]` (pc 37, `Site.ld 1`) and
`seq_lens[req]` (pc 41, `Site.ld 2`); the query length follows the second, the request values
of pcs 42 to 129 the third. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

private abbrev p7 : List (Nat × Instr) := Cert.Paths0.path_entry_7

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- A closed fact about the lane index `n < 256`, by evaluation. -/
local macro "pclosed" : tactic =>
  `(tactic| (clear * - hn; revert hn; revert n; decide +kernel))

/-- A frame through an overlay with symbolic values. -/
local macro "pfrr" : tactic =>
  `(tactic| exact fun r hr => (over_frame (by rfl) r hr).trans rfl)

/-- A step that writes an unknown value. -/
local macro "pwr'" : tactic =>
  `(tactic| (
    apply walk_write
    · rfl
    · decide
    · rfl
    · rfl
    · intro u1 hu1
      first
        | exact local_int_shape rfl rfl rfl hu1
        | exact local_move_shape rfl rfl (by simp) hu1
        | exact local_cvt_shape rfl hu1
    intro v
    pnorm))

/-- pcs 43 to 49: the bias count and the past words divided by 128. -/
private theorem seg1 {regs : Nat → Option Value} {cf : Option Bool} {P : BitVec 64}
    {Post : TState → Prop} (h482 : regs 482 = some (.bits 32 P))
    (k : ∀ regs' : Nat → Option Value,
      regs' 483 = some (.bits 32 (shru (positive (addi P (-1023))) 7)) →
      regs' 484 = some (.bits 32 (div128 P)) →
      (∀ r, r ∉ [625, 626, 483, 627, 628, 629, 484] → regs' r = regs r) →
      Walk L g (p7.drop 8) ⟨50, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 1) ⟨43, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_addi (by prd [h482]))
  pex_step (ex_pos (by prd []))
  pex_step (ex_shru (by prd []))
  pex_step (ex_shrs (by prd [h482]))
  pex_step (ex_shru (by prd []))
  pex_step (ex_add (by prd [h482]) (by prd []))
  pex_step (ex_shrs (by prd []))
  exact k _ (by prd []) (by prd []) (by pfrr)

/-- pcs 51 to 55: the bias of `seq + 127` toward zero, the bias offset and the blocks of `seq`. -/
private theorem seg2 {regs : Nat → Option Value} {cf : Option Bool} {S : BitVec 64}
    {Post : TState → Prop} (h630 : regs 630 = some (.bits 32 S))
    (k : ∀ regs' : Nat → Option Value,
      regs' 485 = some (.bits 32 (andi (add32 S (shru (shrs S 31) 25)) (-128))) →
      regs' 634 = some (.bits 32 (div128 S)) →
      (∀ r, r ∉ [630, 631, 632, 633, 634, 485] → regs' r = regs r) →
      Walk L g (p7.drop 14) ⟨56, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 9) ⟨51, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_shrs (by prd [h630]))
  pex_step (ex_shru (by prd []))
  pex_step (ex_add (by prd [h630]) (by prd []))
  pex_step (ex_shrs (by prd []))
  pex_step (ex_andi (by prd []))
  exact k _ (by prd []) (by prd []) (by pfrr)

/-- pcs 56 to 60: `splits + ~split` and the signed and clamped block counts. -/
private theorem seg3 {regs : Nat → Option Value} {cf : Option Bool} {X S : Nat} {N : BitVec 64}
    {Post : TState → Prop} (h478 : regs 478 = some (u32 X)) (h532 : regs 532 = some (b32 S))
    (h634 : regs 634 = some (.bits 32 N))
    (k : ∀ regs' : Nat → Option Value,
      regs' 636 = some (.bits 32 (add32 (BitVec.ofNat 64 S)
        (not32 (BitVec.ofNat 64 (X % 2 ^ 32))))) →
      regs' 486 = some (.bits 32 (iters S (X % 2 ^ 32) N)) →
      regs' 487 = some (.bits 32 (positive (iters S (X % 2 ^ 32) N))) →
      (∀ r, r ∉ [635, 636, 637, 486, 487] → regs' r = regs r) →
      Walk L g (p7.drop 19) ⟨61, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 14) ⟨56, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_not (by prd [h478, u32, b32]))
  pex_step (ex_add (by prd [h532, b32]) (by prd []))
  pex_step (ex_add (by prd []) (by prd [h634]))
  refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => exec_div (n := S)
    (by prd []) (by prd [h532]) hu) ?_
  pnorm
  pex_step (ex_pos (by prd []))
  exact k _ (by prd []) (by prd []) (by prd []) (by pfrr)

private theorem mul6_u32 (Y : Nat) : truncBits 32 (truncBits 32 (BitVec.ofNat 64 (Y % 2 ^ 32)) *
    i32 6) = BitVec.ofNat 64 (Y * 6 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have h6 : i32 6 = BitVec.ofNat 64 6 := by decide
  rw [h6]
  simp only [truncBits, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod Y 6]
  have hy : Y % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  generalize Y % 2 ^ 32 = y at hy ⊢
  have h1 : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  have h2 : y % 2 ^ 32 = y := Nat.mod_eq_of_lt hy
  have h3 : y * 6 % 2 ^ 64 = y * 6 := Nat.mod_eq_of_lt (by omega)
  simp only [h1, h2, h3, show (6 : Nat) % 2 ^ 32 = 6 from rfl]

/-- The guard of query row group `k` of lane `tid` for a query length `q`. -/
private def qOn (tid k : Nat) (q : BitVec 64) : Bool :=
  decide (tid / 8 % 16 + 16 * k < 60) &&
    scmp .gt .s q (BitVec.ofNat 64 ((tid / 8 % 16 + 16 * k) * 10923 / 65536))

private theorem queryOn_qOn (tid k : Nat) (d : D) : queryOn tid k d = qOn tid k (qlen d) := rfl

private theorem walk_abs {rest : List (Nat × Instr)} {pc : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {P : TState → Prop} (F : (Nat → Option Value) → Prop) (hF : F regs)
    (k : ∀ r, F r → Walk L g rest ⟨pc, r, cf, 0, [], none⟩ P) :
    Walk L g rest ⟨pc, regs, cf, 0, [], none⟩ P := k regs hF

/-- The registers pcs 61 to 129 write. -/
private abbrev w45 : List Nat :=
  [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
    189, 644, 81, 82, 83, 39, 84, 645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064,
    2065, 2066, 2067, 2068, 2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650,
    651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953,
    1954, 40]

/-- The row pointer of query row group `gp` as pcs 84 to 128 compute it. -/
private def qPtrW (n Yc S QB : Nat) (X : BitVec 64) (gp : Nat) : Nat :=
  (Yc * 6 + qSumN n gp % 8) % 2 ^ 32 * 128 % 2 ^ 32 * 2 +
    (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat))

set_option linter.unusedSimpArgs false in
/-- pcs 117 to 129: the head offsets, the row pointers of the query row groups and
`warp == 0`. -/
private theorem seg45c {r2 : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {X : BitVec 64} {Post : TState → Prop} (hn : n < 256)
    (g650 : r2 650 = some (b32 (qSumN n 0 % 8))) (g652 : r2 652 = some (b32 (qSumN n 1 % 8)))
    (g654 : r2 654 = some (b32 (qSumN n 2 % 8))) (g656 : r2 656 = some (b32 (qSumN n 3 % 8)))
    (g490 : r2 490 = some (u32 (Yc * 6)))
    (gorg : ∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
      some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat))))
    (h464'' : r2 464 = some (b32 (n / 32)))
    (k : ∀ regs' : Nat → Option Value,
      regs' 40 = some (.pred (decide (n < 32))) →
      (∀ gp : Fin 4, regs' (1951 + gp.val) = some (b64 (qPtrW n Yc S QB X gp.val))) →
      (∀ r, r ∉ [657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953, 1954, 40] →
        regs' r = r2 r) →
      Walk L g [] ⟨130, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 75) ⟨117, r2, cf, 0, [], none⟩ Post := by
  simp only [p7, Cert.Paths0.path_entry_7, List.drop]
  rw [regs_over' r2]
  have g2064 := gorg 0
  have g2066 := gorg 1
  have g2068 := gorg 2
  have g2070 := gorg 3
  try simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] at g2064 g2066 g2068 g2070

  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g650, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g652, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g654, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g656, b32]))
  iterate 4 pwalk_step []
  pex_step (ex_madwu (by prd []) (by prd [g2064, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2066, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2068, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2070, b64]) (by decide))
  pex_step (ex_seteq (by prd [h464'', b32]))
  refine k _ ?_ ?_ (by pfrr)
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq]
    pclosed
  · intro gp
    have h8 : ∀ gp : Fin 4, qSumN n gp % 8 < 8 := fun gp => Nat.mod_lt _ (by decide)
    fin_cases gp <;>
    · pread []
      simp only [qPtrW, b64, Option.some.injEq, Value.bits.injEq, true_and]
      generalize sx S * sx (add32 X _).toNat = P
      have := h8 0
      have := h8 1
      have := h8 2
      have := h8 3
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod] at *
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, r32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, BitVec.toNat_ofInt, Nat.reducePow, Nat.cast_pow, Int.reducePow,
        Int.reduceMod, Int.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff, ↓reduceIte,
        Nat.cast_ofNat]
      omega

set_option linter.unusedSimpArgs false in
/-- pcs 85 to 116: the token rows, their origins and the head offset. -/
private theorem seg45b {r : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {X : BitVec 64} {vf : Value} {Post : TState → Prop} (hn : n < 256)
    (f641 : r 641 = some (b32 (qTokN n 3))) (f642 : r 642 = some (b32 (qTokN n 2)))
    (f643 : r 643 = some (b32 (qTokN n 1))) (f644 : r 644 = some (b32 (qTokN n 0)))
    (f182 : r 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))))
    (f185 : r 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))))
    (f186 : r 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))))
    (f187 : r 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))))
    (f188 : r 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))))
    (f189 : r 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))))
    (h610' : r 610 = some vf) (hvf : bitsOf vf = some X) (h526' : r 526 = some (b32 S))
    (h2018' : r 2018 = some (b64 QB)) (h479' : r 479 = some (u32 Yc))
    (k : ∀ r2 : Nat → Option Value,
      r2 650 = some (b32 (qSumN n 0 % 8)) → r2 652 = some (b32 (qSumN n 1 % 8)) →
      r2 654 = some (b32 (qSumN n 2 % 8)) → r2 656 = some (b32 (qSumN n 3 % 8)) →
      r2 490 = some (u32 (Yc * 6)) →
      (∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
        some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat)))) →
      (∀ x, x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] → r2 x = r x) →
      Walk L g (p7.drop 75) ⟨117, r2, cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 42) ⟨84, r, cf, 0, [], none⟩ Post := by
  simp only [p7, Cert.Paths0.path_entry_7, List.drop] at k ⊢
  rw [regs_over' r]
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f644, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f643, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f642, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f641, b32]))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_mul6 (by prd [h479', u32, b32]))
  iterate 16 pwalk_step [f182, f185, f186, f187, f188, f189]
  refine walk_abs (F := fun r2 => r2 650 = some (b32 (qSumN n 0 % 8)) ∧
      r2 652 = some (b32 (qSumN n 1 % 8)) ∧ r2 654 = some (b32 (qSumN n 2 % 8)) ∧
      r2 656 = some (b32 (qSumN n 3 % 8)) ∧ r2 490 = some (u32 (Yc * 6)) ∧
      (∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
        some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat)))) ∧
      ∀ x, x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] → r2 x = r x)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, by pfrr⟩ ?_
  rotate_left 4
  · pread []
    simp only [u32, b32, mul6_u32]
  · intro gp
    fin_cases gp <;>
    · pread []
      simp only [BitVec.toNat_ofNat, sx_mod2_64, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
      rfl
  rotate_left 1
  all_goals try (pread []; simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]; pclosed)
  rintro r2 ⟨g650, g652, g654, g656, g490, gorg, fr2⟩
  exact k r2 g650 g652 g654 g656 g490 gorg fr2

set_option linter.unusedSimpArgs false in
/-- pcs 61 to 83: the lane's row data and the query guards. -/
private theorem seg45a {regs : Nat → Option Value} {cf : Option Bool} {n : Nat}
    {Y : BitVec 64} {Post : TState → Prop} (hn : n < 256)
    (h462 : regs 462 = some (b32 n)) (h481 : regs 481 = some (.bits 32 Y))
    (k : ∀ r' : Nat → Option Value,
      r' 488 = some (b32 (n % 128)) →
      r' 81 = some (.pred (qOn n 0 (truncBits 32 Y))) →
      r' 82 = some (.pred (qOn n 1 (truncBits 32 Y))) →
      r' 83 = some (.pred (qOn n 2 (truncBits 32 Y))) →
      r' 84 = some (.pred (qOn n 3 (truncBits 32 Y))) → r' 489 = some (b32 (n % 8 * 8)) →
      r' 641 = some (b32 (qTokN n 3)) → r' 642 = some (b32 (qTokN n 2)) →
      r' 643 = some (b32 (qTokN n 1)) → r' 644 = some (b32 (qTokN n 0)) →
      r' 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))) →
      r' 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))) →
      r' 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))) →
      r' 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))) →
      r' 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))) →
      r' 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))) →
      (∀ x, x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] → r' x = regs x) →
      Walk L g (p7.drop 42) ⟨84, r', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 19) ⟨61, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero]
  simp only [p7, Cert.Paths0.path_entry_7, List.drop] at k
  rw [regs_over' regs]
  pex_step (ex_andi (by prd [h462, b32]))
  refine walk_ev rfl (by decide) rfl rfl (exec_bfe (n := n) (by pread [h462]) (by omega)
    bfe_tid) ?_
  pnorm
  pex_step (ex_ori (by prd []))
  pwalk_step [h462, b32]
  pwalk_step []
  pex_step (ex_cvt16 (by prd []))
  pex_step (ex_or16 (by prd []))
  pex_step (ex_or16 (by prd []))
  pex_step (ex_setltu (by prd []))
  pex_step (ex_cvt16 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_andp (by prd []) (by prd []))
  refine walk_abs (F := fun r => r 488 = some (b32 (n % 128)) ∧
      r 81 = some (.pred (qOn n 0 (truncBits 32 Y))) ∧
      r 82 = some (.pred (qOn n 1 (truncBits 32 Y))) ∧
      r 83 = some (.pred (qOn n 2 (truncBits 32 Y))) ∧
      r 84 = some (.pred (qOn n 3 (truncBits 32 Y))) ∧ r 489 = some (b32 (n % 8 * 8)) ∧
      r 641 = some (b32 (qTokN n 3)) ∧ r 642 = some (b32 (qTokN n 2)) ∧
      r 643 = some (b32 (qTokN n 1)) ∧ r 644 = some (b32 (qTokN n 0)) ∧
      r 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))) ∧
      r 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))) ∧
      r 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))) ∧
      r 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))) ∧
      r 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))) ∧
      r 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))) ∧
      ∀ x, x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] → r x = regs x)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by pfrr⟩ ?_
  · pread []
    simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 0 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 1 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 2 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem]
    congr 1
    · pclosed
    · congr 1
      pclosed
  all_goals try (pread []; simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]; pclosed)
  rintro r ⟨f488, f81, f82, f83, f84, f489, f641, f642, f643, f644, f182, f185, f186, f187, f188,
    f189, fr⟩
  exact k r f488 f81 f82 f83 f84 f489 f641 f642 f643 f644 f182 f185 f186 f187 f188 f189 fr

/-- pcs 61 to 129: the lane's row data, the query guards, the head offset and `warp == 0`. -/
private theorem seg45 {regs : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {Y X : BitVec 64} {vf : Value} {Post : TState → Prop} (hn : n < 256)
    (h462 : regs 462 = some (b32 n)) (h464 : regs 464 = some (b32 (n / 32)))
    (h479 : regs 479 = some (u32 Yc)) (h481 : regs 481 = some (.bits 32 Y))
    (h610 : regs 610 = some vf) (hvf : bitsOf vf = some X)
    (h526 : regs 526 = some (b32 S)) (h2018 : regs 2018 = some (b64 QB))
    (k : ∀ regs' : Nat → Option Value,
      regs' 488 = some (b32 (n % 128)) →
      regs' 81 = some (.pred (qOn n 0 (truncBits 32 Y))) →
      regs' 82 = some (.pred (qOn n 1 (truncBits 32 Y))) →
      regs' 83 = some (.pred (qOn n 2 (truncBits 32 Y))) →
      regs' 84 = some (.pred (qOn n 3 (truncBits 32 Y))) →
      regs' 490 = some (u32 (Yc * 6)) →
      regs' 40 = some (.pred (decide (n < 32))) →
      regs' 489 = some (b32 (n % 8 * 8)) →
      (∀ gp : Fin 4, regs' (1951 + gp.val) = some (b64 (qPtrW n Yc S QB X gp.val))) →
      (∀ r, r ∉ w45 → regs' r = regs r) →
      Walk L g [] ⟨130, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 19) ⟨61, regs, cf, 0, [], none⟩ Post := by
  refine seg45a hn h462 h481 fun r f488 f81 f82 f83 f84 f489 f641 f642 f643 f644 f182 f185 f186
    f187 f188 f189 fr => ?_
  have h464' : r 464 = some (b32 (n / 32)) := (fr 464 (by decide)).trans h464
  refine seg45b hn f641 f642 f643 f644 f182 f185 f186 f187 f188 f189
    ((fr 610 (by decide)).trans h610) hvf ((fr 526 (by decide)).trans h526)
    ((fr 2018 (by decide)).trans h2018) ((fr 479 (by decide)).trans h479)
    fun r2 g650 g652 g654 g656 g490 gorg fr2 => ?_
  refine seg45c hn g650 g652 g654 g656 g490 gorg ((fr2 464 (by decide)).trans h464')
    fun r3 h40 hptr fr3 => ?_
  refine k r3 ?_ ?_ ?_ ?_ ?_ ?_ h40 ?_ hptr ?_
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f488)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f81)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f82)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f83)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f84)
  · exact (fr3 _ (by decide)).trans g490
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f489)
  · intro x hx
    have s3 : x ∉ [657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953, 1954, 40] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    have s2 : x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    have s1 : x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    exact (fr3 x s3).trans ((fr2 x s2).trans (fr x s1))

private theorem not32_u32 (X : Nat) :
    not32 (BitVec.ofNat 64 (X % 2 ^ 32)) = not32 (BitVec.ofNat 64 X) := by
  simp only [not32, r32, trunc_u32]

private theorem iters_u32 (S X : Nat) (N : BitVec 64) : iters S (X % 2 ^ 32) N = iters S X N := by
  simp only [iters, not32_u32]

/-- The registers the prologue writes are prologue writes. -/
private theorem nw {r : Nat} (hr : r ∉ prologueWrites) {W : List Nat}
    (hW : W.all (fun k => decide (k ∈ prologueWrites)) = true) : r ∉ W := fun h =>
  hr (by simpa using List.all_eq_true.mp hW r h)

/-- `max.s32` of a pointer has no rule. -/
private theorem max_ptr {t u : TState} {d a : Nat} {k : Int} {pw : Nat} {gen : Bool}
    {sp : PtrTarget} {off : BitVec 64} (ha : t.regs a = some (.ptr pw gen sp off)) :
    execLocal L g t (.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩) ≠
      .ok u := by
  have hrule : (Op.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  obtain ⟨f, hf⟩ := readBits_ptr (L := L) (g := g) (w := 32) ha
  simp only [execLocal, hrule, execInt, DType.width, hf, bind, Except.bind, ne_eq, reduceCtorEq,
    not_false_eq_true]

/-- A 64-bit address word of the request loads, by the numbers. -/
local macro "p64" : tactic => `(tactic| (
  try simp only [show (some IType.u == some IType.s) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, show (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, ctaZ, reqOf,
    reqAddr, Fin.isValue, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat]
  omega))

private theorem sreg_ctaid (L : Launch) (g : Nat) (d : Dim) :
    sregValue L g ⟨.ctaid, some d⟩ = some ((L.ctaidOf (g / L.block)).get d) := rfl

/-- **The entry**: the `setmaxnreg` at pc 27, then the coordinates and the first address. -/
theorem step_sMax (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.sMax, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_setMaxReg_0) Cert.Shard0.code_setMaxReg_0 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_set_max_reg Cert.Shard0.code_setMaxReg_0 Cert.Shard0.code_setMaxReg_0
    (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, -⟩ := ha
  refine post_walk (d' := ⟨.ld 0, a, b, c, e, f⟩) rfl Cert.Paths0.path_entry_4_ok ?_
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 27 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain ⟨h3, h462, h463, h464, h532, h531, h530, h529, h528, h2020, h1949, h534, h527, h526,
    h2022, h2021, h2019, h2018⟩ := entry_regs (regs := regs) hR hF
  rw [next_over]
  dsimp only [Cert.Paths0.path_entry_4]
  pwalk [sreg_ctaid, h2022]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_, ?_⟩
  · simp only [Regs, Coords, ReqRegs, rX, rY, rZ, rReq, rReq4]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ => ?_⟩ <;> pval []
    · p64
    · p64
  · exact hi.1
  · simp [Payload, Site.pc]

/-- **The fence after the initializations**: the gate's barrier follows. -/
theorem step_fnc0 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.fnc0, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_fence_0) Cert.Shard0.code_fence_0 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_fence_proxy Cert.Shard0.code_fence_0 Cert.Shard0.code_fence_0] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  have h130 : 130 ≤ Site.pc .fnc0 := by decide
  refine .inr (.inl ⟨⟨.bar2, a, b, c, e, f⟩, rfl, reach_here ⟨⟨R0, ?_, hsub, hacc, hfl, hR, hF,
    hr⟩, trivial, payload_keep hi.2 h130 rfl rfl⟩⟩)
  show t.pc + 1 = _
  rw [hpc]
  rfl

/-- The shape of a request load: a weak global `ld.b32` into one register. -/
private theorem ld_shape (ins : Instr) (r base : Nat)
    (h : ins = ⟨none, .mem ⟨.load, some .global, .weak, none, .int .b 32, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.reg base 64, 0⟩, [some r], [], false⟩⟩) :
    ∃ a, ins = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧ a.locSpace? = some .global ∧
      a.addr.base = .reg base 64 ∧ a.kind = .load ∧ a.sem = .weak ∧ a.nc = false ∧
      a.regs = [r] ∧ (Op.mem a).isLocal = false := by
  subst h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The first request load** (`cu_seqlens_q[req]`, pc 34). -/
theorem step_ld0 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 0, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_1 610 2055 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_1) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h2055, h2058⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  replace h2058 : regs 2058 = some (b64 (4 * reqOf L g)) := by
    rw [← rReq4]; exact h2058 (by decide)
  replace h2055 : regs 2055 = some (b64 (reqAddr Q L g 0)) := by
    rw [show 2055 = regReq 0 from (rReq 0).symm]; exact h2055
  obtain rfl : pc = 34 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 0, a, b, c, e, f⟩ ⟨Site.pc (.ld 0), .rd acc bs⟩ =
        some (some ⟨.ld 1, v, b, c, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_5_ok ?_
    simp only [Cert.Paths0.path_entry_5]
    pwalk [h2055]
    apply walk_nil
    obtain ⟨-, h1, h2⟩ := hi.1
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ⟨h1, h2⟩, ?_⟩
    · refine ⟨coords_keep hco (by pkeep), ?_, ?_, fun _ => ?_⟩
      · rw [rFirst]; pval []
      · rw [rReq]; pval [h2055]; p64
      · rw [rReq4]; pval [h2058]
    · simp [Payload, Site.pc]

/-- **The second request load** (`cu_seqlens_q[req + 1]`, pc 37) and the query length. -/
theorem step_ld1 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 1, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_2 611 2056 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_2) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h610, -, h2058⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  replace h2058 : regs 2058 = some (b64 (4 * reqOf L g)) := by
    rw [← rReq4]; exact h2058 (by decide)
  obtain rfl : pc = 37 := hpc
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  have h2021 := (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h610 : regs 610 = some a := by rw [← rFirst]; exact h610
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 1, a, b, c, e, f⟩ ⟨Site.pc (.ld 1), .rd acc bs⟩ =
        some (some ⟨.ld 2, a, v, c, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_6_ok ?_
    simp only [Cert.Paths0.path_entry_6]
    refine walk_sub (va := v) (vb := a) rfl (by decide) rfl (by pread []) (by pread [h610])
      fun hbits _ => ?_
    pnorm
    pwalk [h2021, h2058]
    apply walk_nil
    obtain ⟨-, h2⟩ := hi.1
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, h2, ?_⟩
    · refine ⟨coords_keep hco (by pkeep), ?_, ?_, ?_, fun h => absurd h (by decide)⟩
      · rw [rFirst]; pval [h610]
      · rw [rLen]; pval [lenV]
      · rw [rReq]; pval []; p64
    · exact ⟨fun _ => hbits, fun h => absurd h (by simp [Site.pc])⟩

theorem step_ld2 (hp : Pre Q L m) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 2, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_3 612 2057 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_3) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h610, h481, -⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = 41 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h610 : regs 610 = some a := by rw [← rFirst]; exact h610
  replace h481 : regs 481 = some (subValue b a) := by rw [← rLen]; exact h481
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp (hi.2.1 (by simp [Site.pc]))
  obtain ⟨-, h462, -, h464, h532, -, -, -, -, -, -, -, -, h526, -, -, -, h2018⟩ :=
    entry_regs (regs := regs) hR hF
  obtain ⟨h478, h479, h480⟩ := coords_iff.mp hco
  replace h478 : regs 478 = some (u32 (ctaX L g)) := h478
  replace h479 : regs 479 = some (u32 (ctaY L g)) := h479
  replace h480 : regs 480 = some (u32 (ctaZ L g)) := h480
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 2, a, b, c, e, f⟩ ⟨Site.pc (.ld 2), .rd acc bs⟩ =
        some (some ⟨.el 0, a, b, v, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_7_ok ?_
    refine walk_sub (va := v) (vb := subValue b a) (rest := p7.drop 1) rfl (by decide) rfl
      (by prd []) (by prd [h481]) fun hlen hbits => ?_
    have hlen' : subValue b a = .bits 32 (sub32 (word b) (word a)) := by
      cases b <;> simp_all [subValue, bitsOf]
    by_cases hptr : ∃ pw gen sp off, v = .ptr pw gen sp off
    · obtain ⟨pw, gen, sp, off, rfl⟩ := hptr
      simp only [subValue]
      pnorm
      refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
      have hrule : (Op.int ⟨.add, .int .s 32, false, [some 625], [.reg 482, .imm (-1023)]⟩).rule =
          some .threadInt := rfl
      simp only [execLocal, hrule] at hu
      obtain ⟨q, rfl⟩ := add_ptr (by prd []) hu
      pnorm
      exact walk_local rfl (by decide) rfl rfl fun u2 hu2 => absurd hu2 (max_ptr (by prd []))
    · have hnp : ∀ pw gen sp off, v ≠ .ptr pw gen sp off := fun pw gen sp off h =>
        hptr ⟨pw, gen, sp, off, h⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hbits hnp)
      have hsv : subValue v (subValue b a) = .bits 32 (sub32 (word v) (word (subValue b a))) := by
        cases v with
        | ptr => simp [bitsOf] at hx
        | _ => rfl
      rw [hsv, hlen']
      pnorm
      refine seg1 (by prd []) fun r1 h483 h484 f1 => ?_
      rw [regs_over' r1]
      refine walk_addi (va := v) (x := x) rfl (by decide) rfl
        ((f1 612 (by decide)).trans (by prd [])) hx ?_
      pnorm
      refine seg2 (by prd []) fun r2 h485 h634 f2 => ?_
      have f2' : ∀ r, r ∉ [630, 631, 632, 633, 634, 485] → r2 r = r1 r := fun r hr =>
        (f2 r hr).trans (over_frame (W := [630]) (by rfl) r
          (fun h => hr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))))
      refine seg3 (X := ctaX L g) (S := Q.splits)
        ((f2' 478 (by decide)).trans ((f1 478 (by decide)).trans (by prd [h478])))
        ((f2' 532 (by decide)).trans ((f1 532 (by decide)).trans (by prd [h532]))) h634
        fun r3 h636 h486 h487 f3 => ?_
      refine seg45 (n := g % L.block) (Yc := ctaY L g) htid
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h462]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h464]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h479]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h481, hlen']))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h610])))) hxa
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h526]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h2018]))))
        fun r4 h488 hq0 hq1 hq2 hq3 h490 h40 h489 hptr f4 => ?_
      apply walk_nil
      have wv : word v = truncBits 32 x := by simp only [word, hx, Option.getD]
      have ch : ∀ r, r ∉ prologueWrites → r4 r = toRegsOver [(482, .bits 32 (sub32 (word v)
          (word (.bits 32 (sub32 (word b) (word a)))))), (612, v)] regs r := fun r hr => by
        rw [f4 _ (nw hr (by rw [writes_eq]; decide)), f3 _ (nw hr (by rw [writes_eq]; decide)),
          f2' _ (nw hr (by rw [writes_eq]; decide)), f1 _ (nw hr (by rw [writes_eq]; decide))]
      have via : ∀ r, r ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642,
          188, 643, 189, 644, 81, 82, 83, 39, 84, 645, 646, 647, 648, 2059, 2060, 2061, 2062,
          2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196,
          197, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664,
          1951, 1952, 1953, 1954, 40] → r ∉ [635, 636, 637, 486, 487] →
          r ∉ [630, 631, 632, 633, 634, 485] → r4 r = r1 r :=
        fun r h4 h3 h2 => (f4 r h4).trans ((f3 r h3).trans (f2' r h2))
      refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, fun r hr => (ch r hr).trans ?_, ?_⟩, trivial, ?_⟩
      · rw [over_frame (W := [482, 612]) (by rfl) r (nw hr (by rw [writes_eq]; decide))]
        exact hF r hr
      · refine ⟨coords_iff.mpr ⟨?_, ?_, ?_⟩, request_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd rfl h⟩
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h478]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h479]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h480]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h610]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h481]))
        · refine (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans ?_)
          pread []
          simp only [priorV, lenV]
          rw [hsv, hlen']
        · refine (via _ (by decide) (by decide) (by decide)).trans (h483.trans ?_)
          simp only [priorV, lenV]
          rw [hsv, hlen']
          simp only [addi, r32, truncBits_idem, bitsOf, Option.getD_some]
        · refine (via _ (by decide) (by decide) (by decide)).trans (h484.trans ?_)
          simp only [priorV, lenV]
          rw [hsv, hlen']
          simp only [div128, add32, shrs, shru, r32, truncBits_idem, bitsOf, Option.getD_some]
        · refine (f4 _ (by decide)).trans ((f3 _ (by decide)).trans (h485.trans ?_))
          simp only [biased, seq127]
          rw [wv]
          simp only [addi, r32, truncBits_idem]
        · refine (f4 _ (by decide)).trans (h636.trans ?_)
          simp only [shiftW, not32_u32]
        · refine (f4 _ (by decide)).trans (h486.trans ?_)
          simp only [numW, seq127]
          rw [wv, iters_u32]
          simp only [addi, r32, truncBits_idem]
        · refine (f4 _ (by decide)).trans (h487.trans ?_)
          simp only [numW, seq127]
          rw [wv, iters_u32]
          simp only [addi, r32, truncBits_idem]
        · exact h488
        · exact h490
        · exact h40
        on_goal 5 =>
          refine ⟨?_, fun gp => ?_⟩
          · rw [rLaneCol]; exact h489
          · rw [rQPtr]
            change r4 (1951 + gp.val) = _
            rw [hptr gp]
            simp only [qPtrW, qPtrN, qHoffN, qOrigN, word, hxa, Option.getD_some, add32, r32,
              truncBits_idem, tidOf, ctaY]
        all_goals
          rw [queryOn_qOn]
          first
            | refine hq0.trans ?_
            | refine hq1.trans ?_
            | refine hq2.trans ?_
            | refine hq3.trans ?_
          simp only [qlen, hlen', word, bitsOf, Option.getD]
      · exact ⟨fun _ => by rw [hxa]; rfl, fun _ => ⟨_, hlen'⟩⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

/-! ## Ref.PrologueV5Scan -/

section

public section

/-! # The prologue's query scan and query loads (pcs 316 to 525)

The preload ends at pc 316 (`$L__BB0_26`), reached from the preload gate when the CTA preloads no
block and after the last copy of the last preloaded block. The code loads the token count, the
output and LSE bases, computes the softmax's TMEM column base and the 64 query addresses, and
zeroes the query halves (pcs 316 to 387); then each group of 16 guarded query loads (`Site.ldq`,
pcs 388 + 2 j, each but the last followed by a `mov` zeroing the next destination) runs when its
row is valid (`querySite`), and the store addresses follow (pcs 515 to 525). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the query loads -/

/-- Query load `j`: `@%p ld.global.b16` of address register `2077 + j`, guarded by the row group's
predicate. -/
@[expose] def qLoad (j : Nat) : Instr :=
  ⟨some (81 + j / 16, false), .mem ⟨.load, some .global, .weak, none, .int .b 16, 1, .same, false,
    false, ⟨none, none, none, none, none⟩, ⟨.reg (2077 + j) 64, 0⟩,
    [some (if j = 0 then 198 else 199 + j)], [], false⟩⟩

/-- The `mov.u16` zeroing the destination of query load `j + 1`. -/
@[expose] def qMov (j : Nat) : Instr :=
  ⟨none, .move ⟨.scalar, .int .u 16, [some (200 + j)], [.reg 199]⟩⟩

private theorem q_code' : ∀ (n : Nat) (h : n < 64),
    kernel.code[Site.pc (.ldq ⟨n, h⟩)]? = some (qLoad n)
  | 0, _ => Cert.Shard0.code_load_10
  | 1, _ => Cert.Shard0.code_load_11
  | 2, _ => Cert.Shard0.code_load_12
  | 3, _ => Cert.Shard0.code_load_13
  | 4, _ => Cert.Shard0.code_load_14
  | 5, _ => Cert.Shard0.code_load_15
  | 6, _ => Cert.Shard0.code_load_16
  | 7, _ => Cert.Shard0.code_load_17
  | 8, _ => Cert.Shard0.code_load_18
  | 9, _ => Cert.Shard0.code_load_19
  | 10, _ => Cert.Shard0.code_load_20
  | 11, _ => Cert.Shard0.code_load_21
  | 12, _ => Cert.Shard0.code_load_22
  | 13, _ => Cert.Shard0.code_load_23
  | 14, _ => Cert.Shard0.code_load_24
  | 15, _ => Cert.Shard0.code_load_25
  | 16, _ => Cert.Shard0.code_load_26
  | 17, _ => Cert.Shard0.code_load_27
  | 18, _ => Cert.Shard0.code_load_28
  | 19, _ => Cert.Shard0.code_load_29
  | 20, _ => Cert.Shard0.code_load_30
  | 21, _ => Cert.Shard0.code_load_31
  | 22, _ => Cert.Shard0.code_load_32
  | 23, _ => Cert.Shard0.code_load_33
  | 24, _ => Cert.Shard0.code_load_34
  | 25, _ => Cert.Shard0.code_load_35
  | 26, _ => Cert.Shard0.code_load_36
  | 27, _ => Cert.Shard0.code_load_37
  | 28, _ => Cert.Shard0.code_load_38
  | 29, _ => Cert.Shard0.code_load_39
  | 30, _ => Cert.Shard0.code_load_40
  | 31, _ => Cert.Shard0.code_load_41
  | 32, _ => Cert.Shard0.code_load_42
  | 33, _ => Cert.Shard0.code_load_43
  | 34, _ => Cert.Shard0.code_load_44
  | 35, _ => Cert.Shard0.code_load_45
  | 36, _ => Cert.Shard0.code_load_46
  | 37, _ => Cert.Shard0.code_load_47
  | 38, _ => Cert.Shard0.code_load_48
  | 39, _ => Cert.Shard0.code_load_49
  | 40, _ => Cert.Shard0.code_load_50
  | 41, _ => Cert.Shard0.code_load_51
  | 42, _ => Cert.Shard0.code_load_52
  | 43, _ => Cert.Shard0.code_load_53
  | 44, _ => Cert.Shard0.code_load_54
  | 45, _ => Cert.Shard0.code_load_55
  | 46, _ => Cert.Shard0.code_load_56
  | 47, _ => Cert.Shard0.code_load_57
  | 48, _ => Cert.Shard0.code_load_58
  | 49, _ => Cert.Shard0.code_load_59
  | 50, _ => Cert.Shard0.code_load_60
  | 51, _ => Cert.Shard0.code_load_61
  | 52, _ => Cert.Shard0.code_load_62
  | 53, _ => Cert.Shard0.code_load_63
  | 54, _ => Cert.Shard0.code_load_64
  | 55, _ => Cert.Shard0.code_load_65
  | 56, _ => Cert.Shard0.code_load_66
  | 57, _ => Cert.Shard0.code_load_67
  | 58, _ => Cert.Shard0.code_load_68
  | 59, _ => Cert.Shard0.code_load_69
  | 60, _ => Cert.Shard0.code_load_70
  | 61, _ => Cert.Shard0.code_load_71
  | 62, _ => Cert.Shard1.code_load_72
  | 63, _ => Cert.Shard1.code_load_73
  | _ + 64, h => absurd h (by omega)

theorem q_code (j : Fin 64) : kernel.code[Site.pc (.ldq j)]? = some (qLoad j.val) :=
  q_code' j.val j.isLt

private theorem m_code' : ∀ (n : Nat) (_ : n < 63), kernel.code[389 + 2 * n]? = some (qMov n)
  | 0, _ => codeTable_getElem? Cert.Paths0.path_entry_51_ok (List.mem_singleton_self _)
  | 1, _ => codeTable_getElem? Cert.Paths0.path_entry_52_ok (List.mem_singleton_self _)
  | 2, _ => codeTable_getElem? Cert.Paths0.path_entry_53_ok (List.mem_singleton_self _)
  | 3, _ => codeTable_getElem? Cert.Paths0.path_entry_54_ok (List.mem_singleton_self _)
  | 4, _ => codeTable_getElem? Cert.Paths0.path_entry_55_ok (List.mem_singleton_self _)
  | 5, _ => codeTable_getElem? Cert.Paths0.path_entry_56_ok (List.mem_singleton_self _)
  | 6, _ => codeTable_getElem? Cert.Paths0.path_entry_57_ok (List.mem_singleton_self _)
  | 7, _ => codeTable_getElem? Cert.Paths0.path_entry_58_ok (List.mem_singleton_self _)
  | 8, _ => codeTable_getElem? Cert.Paths0.path_entry_59_ok (List.mem_singleton_self _)
  | 9, _ => codeTable_getElem? Cert.Paths0.path_entry_60_ok (List.mem_singleton_self _)
  | 10, _ => codeTable_getElem? Cert.Paths0.path_entry_61_ok (List.mem_singleton_self _)
  | 11, _ => codeTable_getElem? Cert.Paths0.path_entry_62_ok (List.mem_singleton_self _)
  | 12, _ => codeTable_getElem? Cert.Paths0.path_entry_63_ok (List.mem_singleton_self _)
  | 13, _ => codeTable_getElem? Cert.Paths0.path_entry_64_ok (List.mem_singleton_self _)
  | 14, _ => codeTable_getElem? Cert.Paths0.path_entry_65_ok (List.mem_singleton_self _)
  | 15, _ => codeTable_getElem? Cert.Paths0.path_entry_66_ok (List.mem_singleton_self _)
  | 16, _ => codeTable_getElem? Cert.Paths0.path_entry_67_ok (List.mem_singleton_self _)
  | 17, _ => codeTable_getElem? Cert.Paths0.path_entry_68_ok (List.mem_singleton_self _)
  | 18, _ => codeTable_getElem? Cert.Paths0.path_entry_69_ok (List.mem_singleton_self _)
  | 19, _ => codeTable_getElem? Cert.Paths0.path_entry_70_ok (List.mem_singleton_self _)
  | 20, _ => codeTable_getElem? Cert.Paths0.path_entry_71_ok (List.mem_singleton_self _)
  | 21, _ => codeTable_getElem? Cert.Paths0.path_entry_72_ok (List.mem_singleton_self _)
  | 22, _ => codeTable_getElem? Cert.Paths0.path_entry_73_ok (List.mem_singleton_self _)
  | 23, _ => codeTable_getElem? Cert.Paths0.path_entry_74_ok (List.mem_singleton_self _)
  | 24, _ => codeTable_getElem? Cert.Paths0.path_entry_75_ok (List.mem_singleton_self _)
  | 25, _ => codeTable_getElem? Cert.Paths0.path_entry_76_ok (List.mem_singleton_self _)
  | 26, _ => codeTable_getElem? Cert.Paths0.path_entry_77_ok (List.mem_singleton_self _)
  | 27, _ => codeTable_getElem? Cert.Paths0.path_entry_78_ok (List.mem_singleton_self _)
  | 28, _ => codeTable_getElem? Cert.Paths0.path_entry_79_ok (List.mem_singleton_self _)
  | 29, _ => codeTable_getElem? Cert.Paths0.path_entry_80_ok (List.mem_singleton_self _)
  | 30, _ => codeTable_getElem? Cert.Paths0.path_entry_81_ok (List.mem_singleton_self _)
  | 31, _ => codeTable_getElem? Cert.Paths0.path_entry_82_ok (List.mem_singleton_self _)
  | 32, _ => codeTable_getElem? Cert.Paths0.path_entry_83_ok (List.mem_singleton_self _)
  | 33, _ => codeTable_getElem? Cert.Paths0.path_entry_84_ok (List.mem_singleton_self _)
  | 34, _ => codeTable_getElem? Cert.Paths0.path_entry_85_ok (List.mem_singleton_self _)
  | 35, _ => codeTable_getElem? Cert.Paths0.path_entry_86_ok (List.mem_singleton_self _)
  | 36, _ => codeTable_getElem? Cert.Paths0.path_entry_87_ok (List.mem_singleton_self _)
  | 37, _ => codeTable_getElem? Cert.Paths0.path_entry_88_ok (List.mem_singleton_self _)
  | 38, _ => codeTable_getElem? Cert.Paths0.path_entry_89_ok (List.mem_singleton_self _)
  | 39, _ => codeTable_getElem? Cert.Paths0.path_entry_90_ok (List.mem_singleton_self _)
  | 40, _ => codeTable_getElem? Cert.Paths0.path_entry_91_ok (List.mem_singleton_self _)
  | 41, _ => codeTable_getElem? Cert.Paths0.path_entry_92_ok (List.mem_singleton_self _)
  | 42, _ => codeTable_getElem? Cert.Paths0.path_entry_93_ok (List.mem_singleton_self _)
  | 43, _ => codeTable_getElem? Cert.Paths0.path_entry_94_ok (List.mem_singleton_self _)
  | 44, _ => codeTable_getElem? Cert.Paths0.path_entry_95_ok (List.mem_singleton_self _)
  | 45, _ => codeTable_getElem? Cert.Paths0.path_entry_96_ok (List.mem_singleton_self _)
  | 46, _ => codeTable_getElem? Cert.Paths0.path_entry_97_ok (List.mem_singleton_self _)
  | 47, _ => codeTable_getElem? Cert.Paths0.path_entry_98_ok (List.mem_singleton_self _)
  | 48, _ => codeTable_getElem? Cert.Paths0.path_entry_99_ok (List.mem_singleton_self _)
  | 49, _ => codeTable_getElem? Cert.Paths0.path_entry_100_ok (List.mem_singleton_self _)
  | 50, _ => codeTable_getElem? Cert.Paths0.path_entry_101_ok (List.mem_singleton_self _)
  | 51, _ => codeTable_getElem? Cert.Paths0.path_entry_102_ok (List.mem_singleton_self _)
  | 52, _ => codeTable_getElem? Cert.Paths0.path_entry_103_ok (List.mem_singleton_self _)
  | 53, _ => codeTable_getElem? Cert.Paths0.path_entry_104_ok (List.mem_singleton_self _)
  | 54, _ => codeTable_getElem? Cert.Paths0.path_entry_105_ok (List.mem_singleton_self _)
  | 55, _ => codeTable_getElem? Cert.Paths0.path_entry_106_ok (List.mem_singleton_self _)
  | 56, _ => codeTable_getElem? Cert.Paths0.path_entry_107_ok (List.mem_singleton_self _)
  | 57, _ => codeTable_getElem? Cert.Paths0.path_entry_108_ok (List.mem_singleton_self _)
  | 58, _ => codeTable_getElem? Cert.Paths0.path_entry_109_ok (List.mem_singleton_self _)
  | 59, _ => codeTable_getElem? Cert.Paths0.path_entry_110_ok (List.mem_singleton_self _)
  | 60, _ => codeTable_getElem? Cert.Paths0.path_entry_111_ok (List.mem_singleton_self _)
  | 61, _ => codeTable_getElem? Cert.Paths0.path_entry_112_ok (List.mem_singleton_self _)
  | 62, _ => codeTable_getElem? Cert.Paths1.path_entry_113_ok (List.mem_singleton_self _)
  | _ + 63, h => absurd h (by omega)

theorem m_code (j : Fin 63) : kernel.code[389 + 2 * j.val]? = some (qMov j.val) :=
  m_code' j.val j.isLt

theorem m_plain : ∀ j : Fin 63, plainU (389 + 2 * j.val) (qMov j.val) = true := by decide

/-! ## The query states -/

/-- The registers of `Post5`. -/
abbrev post5Regs : List Nat :=
  [478, 479, 480, 610, 481, 482, 483, 484, 485, 636, 486, 487, 488, 490, 40, 81, 82, 83, 84, 666,
    613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 492, 493, 1912, 177, 533, 2024,
    2023, 491, 199, 489, 1951, 1952, 1953, 1954]

theorem lane_keep {t t' : TState} (h : QLanes Q L g d t)
    (hk : ∀ r, 2077 ≤ r → r < 2141 → t'.regs r = t.regs r) : QLanes Q L g d t' := by
  intro j
  have := h j
  rw [rLane] at this ⊢
  exact (hk _ (by omega) (by omega)).trans this

/-- A concrete state of the query part at `pc`: the frame and the registers of `Post5`. -/
@[expose] def QAt (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value)
    (d : D) (pc : Nat) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Entry Q L g w R0 ∧ Frame R0 t ∧
    Post5 Q L g w d t ∧ QLanes Q L g d t

section Q
variable {R0 : Nat → Option Value} {d : D}

theorem qat_pc {pc pc' : Nat} {t : TState} (he : pc = pc') (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d pc' t := by subst he; exact h

/-- `Post5` and the frame survive a write of a prologue register outside `Post5`. -/
theorem qat_write {pc r : Nat} {v : Value} {t : TState} (hw : r ∈ prologueWrites)
    (hn : r ∉ post5Regs) (hl : r < 2077) (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d (pc + 1) (PTX.next (setReg t r v)) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, ⟨hco, hrq, hmb, hpl, htl⟩, hql⟩ := h
  have hk : ∀ r' ∈ post5Regs, (PTX.next (setReg t r v)).regs r' = t.regs r' := fun r' hr' =>
    Function.update_of_ne (fun h => hn (by subst h; exact hr')) _ _
  have k : ∀ l : List Nat, (∀ r' ∈ l, r' ∈ post5Regs) →
      ∀ r' ∈ l, (PTX.next (setReg t r v)).regs r' = t.regs r' := fun l hl r' hr' =>
    hk r' (hl r' hr')
  refine ⟨by simp [PTX.next, setReg, hpc], hs, ha, hf, hR, fun r' hr' => ?_,
    ⟨coords_keep hco (k _ (by decide)), request_keep hrq (k _ (by decide)),
    mbars_keep hmb (k _ (by decide)), preload_keep hpl (k _ (by decide)),
    tail_keep htl (k _ (by decide))⟩, lane_keep hql fun r' h1 _ =>
      Function.update_of_ne (by omega) _ _⟩
  have hne : r' ≠ r := fun h => hr' (h ▸ hw)
  exact (Function.update_of_ne hne _ _).trans (hF r' hr')

theorem qat_skip {pc : Nat} {t : TState} (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d (pc + 1) (skip t) := by
  obtain ⟨hpc, -, -, hf, hR, hF, hp5⟩ := h
  exact ⟨by simp [skip, hpc], rfl, rfl, hf, hR, hF, hp5⟩

/-- The query guard of row group `k`. -/
theorem qat_guard {pc : Nat} {t : TState} (k : Fin 4) (h : QAt Q L g w R0 d pc t) :
    t.regs (81 + k.val) = some (.pred (queryOn (g % L.block) k.val d)) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hrq, -⟩, -⟩ := h
  have := hrq.2.2.2.2.2.2.2.2.2.2.2.2.1 k
  rwa [rQry] at this

theorem qmov_write (j : Nat) (hj : j < 63) : 200 + j ∈ prologueWrites ∧ 200 + j ∉ post5Regs := by
  refine ⟨?_, by simp only [post5Regs, List.mem_cons, List.not_mem_nil, or_false]; omega⟩
  rw [writes_eq]
  revert j
  decide

theorem qload_write (j : Nat) (hj : j < 64) :
    (if j = 0 then 198 else 199 + j) ∈ prologueWrites ∧
      (if j = 0 then 198 else 199 + j) ∉ post5Regs := by
  refine ⟨?_, by simp only [post5Regs, List.mem_cons, List.not_mem_nil, or_false]; split <;> omega⟩
  rw [writes_eq]
  revert j
  decide

/-- A skipped query load. -/
theorem qskip (j : Fin 64) {t : TState} (h : QAt Q L g w R0 d (388 + 2 * j.val) t)
    (hg : queryOn (g % L.block) (j.val / 16) d = false) :
    Reach L g t (QAt Q L g w R0 d (389 + 2 * j.val)) := by
  have hr := qat_guard ⟨j.val / 16, by omega⟩ h
  rw [hg] at hr
  refine walk_reach (Step.checkCodeTable_cons (q_code j) Step.checkCodeTable_nil)
    (walk_skip h.1 h.2.2.2.1 hr rfl (walk_nil (qat_pc (by omega) (qat_skip h))))

/-- The `mov` after query load `j`. -/
theorem qmov (j : Fin 63) {t : TState} (h : QAt Q L g w R0 d (389 + 2 * j.val) t) :
    Reach L g t (QAt Q L g w R0 d (390 + 2 * j.val)) := by
  obtain ⟨hw, hn⟩ := qmov_write j.val j.isLt
  refine walk_reach (Step.checkCodeTable_cons (m_code j) Step.checkCodeTable_nil)
    (walk_write h.1 (m_plain j) h.2.2.2.1 rfl
      (fun u1 hu1 => local_move_shape rfl rfl (by simp) hu1) fun v => walk_nil ?_)
  exact qat_pc (by omega) (qat_write hw hn (by omega) h)

/-- Skipped query loads `j` to `j + n - 1`. -/
theorem qskips (n : Nat) : ∀ (j : Nat) {t : TState}, j + n < 64 →
    (∀ i, j ≤ i → i < j + n → queryOn (g % L.block) (i / 16) d = false) →
    QAt Q L g w R0 d (388 + 2 * j) t → Reach L g t (QAt Q L g w R0 d (388 + 2 * (j + n))) := by
  induction n with
  | zero => intro j t _ _ h; exact reach_here h
  | succ n ih =>
    intro j t hj hg h
    refine reach_trans (reach_mono (fun t1 h1 => ?_) (qskip ⟨j, by omega⟩ h (hg j le_rfl
      (by omega))))
    refine reach_trans (reach_mono (fun t2 h2 => ?_) (qmov ⟨j, by omega⟩ h1))
    have := ih (j + 1) (by omega) (fun i h1 h2 => hg i (by omega) (by omega))
      (qat_pc (by simp; omega) h2)
    exact reach_mono (fun t3 h3 => qat_pc (by omega) h3) this

end Q

/-- The state at pc 316, where the preload ends: the frame and the registers of the preload. -/
@[expose] def At316 (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value)
    (d : D) (t : TState) : Prop :=
  t.pc = 316 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Entry Q L g w R0 ∧ Frame R0 t ∧
    Coords L g t ∧ Request Q L g d t ∧ Mbars L 12 t ∧ Preload Q L g d t

private theorem trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

/-- An integer instruction writing a register whose value no later state names. -/
local macro "pw_any" : tactic => `(tactic| (
  apply walk_write
  · rfl
  · decide
  · rfl
  · rfl
  · intro u1 hu1
    exact local_int_shape rfl rfl rfl hu1
  intro _
  pnorm))

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

theorem qLaneN_eq (d : D) (j : Nat) : qLaneN Q L g d j =
    qPtrN Q L g d (j / 16) + 16 * (g % L.block % 8) + (2 * (j % 16 % 8) + 128 * (j % 16 / 8)) :=
  rfl

set_option hygiene false in
/-- A query load address, by the numbers. -/
local macro "plane" : tactic => `(tactic| (
  rw [qLaneN_eq]
  simp only [b64, Option.some.injEq, Value.bits.injEq, true_and, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceMul, Nat.reduceAdd]
  generalize qPtrN Q L g d 0 = P0 at *
  generalize qPtrN Q L g d 1 = P1 at *
  generalize qPtrN Q L g d 2 = P2 at *
  generalize qPtrN Q L g d 3 = P3 at *
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, tidOf]
  omega))

set_option linter.unusedSimpArgs false in
/-- **The scan** (pcs 316 to 387): the token count, the output and LSE bases, the TMEM column base,
the query addresses and the zero halves. -/
theorem scan50 (hp : Pre Q L m) {R0 : Nat → Option Value} {d : D} {t : TState}
    (h : At316 Q L g w R0 d t) : Reach L g t (QAt Q L g w R0 d 388) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, hco, hrq, hmb, hpl⟩ := h
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 316 := hpc
  obtain rfl : sub = 0 := hs
  obtain rfl : acc = [] := ha
  obtain rfl : fault = none := hf
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, h463, -⟩ := entry_regs (regs := regs) hR hF
  have h25 : L.params "_rel_verify_kernel_param_25" = some (BitVec.ofNat 64 Q.nTok) :=
    hp.paramNTok
  have h11 : L.params "_rel_verify_kernel_param_11" = some (BitVec.ofNat 64 Q.lseBase) :=
    hp.paramLse
  have h10 : L.params "_rel_verify_kernel_param_10" = some (BitVec.ofNat 64 Q.oBase) :=
    hp.paramO
  refine walk_reach Cert.Paths0.path_entry_50_ok ?_
  dsimp only [Cert.Paths0.path_entry_50]
  rw [regs_over' regs]
  iterate 3 pwalk_step [h25, h11, h10, DType.width]
  refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
    have hrule : (Op.int ⟨.add, .int .s 32, false, [some 491], [.reg 463, .imm 256]⟩).rule =
        some .threadInt := rfl
    simp only [execLocal, hrule] at hu
    exact add_base (v := w) (by pread [h463]) (by decide) hu) ?_
  pnorm
  have hqp := (request_iff.mp hrq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h489, hptr⟩ := hqp
  rw [rLaneCol] at h489
  change regs 489 = _ at h489
  have h1951 := hptr 0
  have h1952 := hptr 1
  have h1953 := hptr 2
  have h1954 := hptr 3
  simp only [rQPtr, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, Nat.reduceAdd] at h1951 h1952 h1953 h1954
  pwalk_step []
  pex_step (ex_mulwu (k := 2) (by prd [h489, b32]) (by decide))
  pex_step (ex_add64 (by prd [h1951, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1952, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1953, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1954, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  iterate 2 pwalk_step [Nat.reduceEqDiff]
  apply walk_nil
  refine ⟨rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep), ?_⟩,
    ?_⟩
  · rw [tail_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · pval []
    · pval [trunc64]
    · pval [trunc64]
    · pval []
    · pval []
      rfl
  · intro j
    rw [rLane]
    fin_cases j <;> (pread []; plane)

/-- The swizzle of the query stores' lane base (pcs 515 to 519), by evaluation. -/
private theorem swz_eval : ∀ t : Fin 256, truncBits 32 (truncBits 32 (truncBits 32
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 4)).toNat then 0 else truncBits 32
      (BitVec.ofNat 64 (t.val % 2 ^ 32) <<< (truncBits 32 (BitVec.ofInt 64 4)).toNat)) &&&
    truncBits 32 (BitVec.ofInt 64 2032)) ^^^ truncBits 32 (truncBits 32
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else truncBits 32
      (BitVec.ofNat 64 (t.val % 2 ^ 32) <<< (truncBits 32 (BitVec.ofInt 64 1)).toNat)) &&&
    truncBits 32 (BitVec.ofInt 64 112))) = BitVec.ofNat 64 (qSwz t.val) := by decide +kernel

private theorem qswz_lt : ∀ t : Fin 256, qSwz t.val < 2048 := by decide +kernel

set_option linter.unusedSimpArgs false in
/-- The store addresses (pcs 515 to 525) and the first store. -/
theorem qstores {R0 : Nat → Option Value} {d : D} {t : TState} (htid : g % L.block < 256)
    (h : QAt Q L g w R0 d 515 t) :
    Reach L g t (AtR Q L g w R0 {d with site := .stq 0 0}) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, ⟨hco, hrq, hmb, hpl, htl⟩, -⟩ := h
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 515 := hpc
  obtain rfl : sub = 0 := hs
  obtain rfl : acc = [] := ha
  obtain rfl : fault = none := hf
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, h462, -⟩ := entry_regs (regs := regs) hR hF
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hmb).1
  refine walk_reach Cert.Paths1.path_entry_114_ok ?_
  dsimp only [Cert.Paths1.path_entry_114]
  rw [regs_over' regs]
  pwalk [h462, h666, u32, Nat.reduceEqDiff]
  apply walk_nil
  have hs := qswz_lt ⟨_, htid⟩
  refine ⟨rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep),
    tail_keep htl (by pkeep)⟩, ?_, ?_⟩
  all_goals
    first | rw [rQBase] | rw [rStq]
    pval []
    rw [swz_eval ⟨_, htid⟩]
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, qStoreAddr,
      qGroup, tidOf, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat, Fin.isValue, Fin.val_zero]
      at hs ⊢
    omega

section Groups
variable {R0 : Nat → Option Value} {d : D}

/-- The successor states of the query part. -/
abbrev QGoal (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (s : Site) (t : TState) :
    Prop :=
  AtD Q L g w {d with site := s} t ∧ inv L g {d with site := s}

theorem qgoal_ldq (j : Fin 64) {t : TState} (h : QAt Q L g w R0 d (Site.pc (.ldq j)) t)
    (hq : queryOn (g % L.block) (j.val / 16) d = true) (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) : QGoal Q L g w d (.ldq j) t :=
  ⟨⟨R0, h⟩, hq, payload_keep hpay h130 rfl rfl⟩

theorem qgoal_stq {t : TState} (htid : g % L.block < 256) (h : QAt Q L g w R0 d 515 t)
    (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) : Reach L g t (QGoal Q L g w d (.stq 0 0)) :=
  reach_mono (fun _ ha => ⟨⟨R0, ha⟩, trivial, payload_keep hpay h130 rfl rfl⟩) (qstores htid h)

theorem fg3 {t : TState} (htid : g % L.block < 256) (h : QAt Q L g w R0 d 484 t)
    (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d 3)) := by
  by_cases hq : queryOn (g % L.block) 3 d = true
  · have hs : querySite (g % L.block) d 3 = .ldq 48 := by simp [querySite, hq]
    rw [hs]
    exact reach_here (qgoal_ldq 48 h hq hpay h130)
  · have hq' : queryOn (g % L.block) 3 d = false := by simpa using hq
    have hs : querySite (g % L.block) d 3 = .stq 0 0 := by simp [querySite, hq']
    rw [hs]
    refine reach_trans (reach_mono (fun t1 h1 => ?_) (qskips 15 48 (by omega)
      (fun i h1 h2 => by rw [show i / 16 = 3 by omega]; exact hq') h))
    exact reach_trans (reach_mono (fun t2 h2 => qgoal_stq htid h2 hpay h130)
      (qskip 63 h1 hq'))

theorem fg_succ (k : Nat) (hk : k < 3) {t : TState}
    (h : QAt Q L g w R0 d (388 + 32 * k) t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc)
    (hnext : ∀ t', QAt Q L g w R0 d (388 + 32 * (k + 1)) t' →
      Reach L g t' (QGoal Q L g w d (querySite (g % L.block) d (k + 1)))) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d k)) := by
  by_cases hq : queryOn (g % L.block) k d = true
  · have hs : querySite (g % L.block) d k = .ldq ⟨16 * k, by omega⟩ := by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp_all [querySite]
    rw [hs]
    exact reach_here (qgoal_ldq ⟨16 * k, by omega⟩ (qat_pc (by simp [Site.pc]; omega) h)
      (by simpa [show 16 * k / 16 = k by omega] using hq) hpay h130)
  · have hq' : queryOn (g % L.block) k d = false := by simpa using hq
    have hs : querySite (g % L.block) d k = querySite (g % L.block) d (k + 1) := by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp_all [querySite]
    rw [hs]
    refine reach_trans (reach_mono (fun t1 h1 => hnext t1 (qat_pc (by omega) h1))
      (qskips 16 (16 * k) (by omega) (fun i h1 h2 => by
        rw [show i / 16 = k by omega]; exact hq') (qat_pc (by omega) h)))

theorem fg (k : Nat) (hk : k < 4) {t : TState} (htid : g % L.block < 256)
    (h : QAt Q L g w R0 d (388 + 32 * k) t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d k)) := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact fg_succ 0 (by omega) h hpay h130 fun t1 h1 => fg_succ 1 (by omega) h1 hpay h130
      fun t2 h2 => fg_succ 2 (by omega) h2 hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg_succ 1 (by omega) h hpay h130
      fun t2 h2 => fg_succ 2 (by omega) h2 hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg_succ 2 (by omega) h hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg3 htid h hpay h130

end Groups

/-- **From the end of the preload to the first query load or the first store.** -/
theorem reach_query (hp : Pre Q L m) {R0 : Nat → Option Value} {d : D} {t : TState}
    (h : At316 Q L g w R0 d t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc) :
    Reach L g t (fun t' => AtD Q L g w {d with site := querySite (g % L.block) d 0} t' ∧
      inv L g {d with site := querySite (g % L.block) d 0}) :=
  reach_trans (reach_mono (fun _ h1 => fg 0 (by omega)
    (by rw [hp.block]; exact Nat.mod_lt _ (by decide)) h1 hpay h130) (scan50 hp h))

/-! ## The query loads -/

/-- **Query load `j`**: the next load of its group, the first valid load of a later group, or the
first store. -/
theorem step_ldq (hp : Pre Q L m) (j : Fin 64) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ldq j, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := qLoad j.val) (q_code j) rfl
    (fun hi => .inr ⟨rfl, by show _ = some (guardAt _, false); rw [guard_ldq, rQry]; rfl,
      hi.1⟩) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires rfl rfl rfl rfl rfl rfl hf
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  have hq0 : QAt Q L g w R0 ⟨.ldq j, a, b, c, e, f⟩ (388 + 2 * j.val) t :=
    ⟨hpc, hsub, hacc, hfl, hR, hF, hr⟩
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    obtain ⟨hw, hn⟩ := qload_write j.val j.isLt
    have hq1 := qat_write (v := v) hw hn (by split <;> omega) hq0
    have hu : afterLoad ⟨pc, regs, cf, 0, [], fault⟩ [if j.val = 0 then 198 else 199 + j.val] bs =
        PTX.next (setReg ⟨pc, regs, cf, 0, [], fault⟩ (if j.val = 0 then 198 else 199 + j.val)
          v) := by
      rw [afterLoad_ok rfl rfl hv]; rfl
    refine post_walk (d' := ⟨afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j, a, b, c, e, f⟩)
      rfl Step.checkCodeTable_nil fun _ => ?_
    show Reach L g (afterLoad _ [if j.val = 0 then 198 else 199 + j.val] bs) _
    rw [hu]
    have h130 : 130 ≤ (Site.ldq j).pc := by simp only [Site.pc]; omega
    have hpay := hi.2
    by_cases h63 : j.val = 63
    · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j = .stq 0 0 := by
        simp [afterQuery, h63]
      rw [hs]
      exact qgoal_stq htid (qat_pc (by omega) hq1) hpay h130
    · refine reach_trans (reach_mono (fun t1 h1 => ?_) (qmov ⟨j.val, by omega⟩
        (qat_pc (by dsimp only; omega) hq1)))
      by_cases hb : (j.val + 1) % 16 = 0
      · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j =
            querySite (g % L.block) ⟨.ldq j, a, b, c, e, f⟩ ((j.val + 1) / 16) := by
          simp [afterQuery, hb, show j.val + 1 < 64 by omega]
        rw [hs]
        exact fg _ (by omega) htid (qat_pc (by simp; omega) h1) hpay h130
      · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j =
            .ldq ⟨j.val + 1, by omega⟩ := by
          simp [afterQuery, hb, show j.val + 1 < 64 by omega]
        rw [hs]
        refine reach_here (qgoal_ldq ⟨j.val + 1, by omega⟩ (qat_pc (by simp [Site.pc]; omega) h1)
          ?_ hpay h130)
        have := hi.1
        rwa [show (j.val + 1) / 16 = j.val / 16 by omega]

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
