-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Tactics.PccClose
public import Tactics.KernelRfl
public import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.ClearExcept
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Ref.Prologue
public import Kernels.InklingRelDecode.Proof.Lib.PlainExec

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

/-! ## Walks over certified local paths -/

/-- The parameter loads of pcs 316 to 318, whose success depends on the launch's parameters: the
walks run them by their values and never tolerate their failure. -/
@[expose] def exactPc (pc : Nat) : Bool := pc == 316 || pc == 317 || pc == 318

/-- A local instruction whose failure a walk may tolerate: a plain one at no `exactPc`. -/
@[expose] def plainU (pc : Nat) (ins : Instr) : Bool := plainAt pc ins && !exactPc pc

theorem plainU_plain {pc : Nat} {ins : Instr} (h : plainU pc ins = true) : plainAt pc ins = true :=
  by simp only [plainU, Bool.and_eq_true] at h; exact h.1

theorem plainU_ne {pc : Nat} {ins : Instr} (h : plainU pc ins = true) : exactPc pc = false := by
  simp only [plainU, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

theorem execInstr_plain {L : Launch} {g pc : Nat} {ins : Instr} {t : TState} (hpc : t.pc = pc)
    (hp : plainAt pc ins = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
  simp only [execInstr, execLocalA_plain (hpc ▸ hp.1) hp.2, Core.execLocalA_nil]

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
