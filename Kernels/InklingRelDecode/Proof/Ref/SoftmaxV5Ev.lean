-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
import Tactics.KernelRfl
public import Lemmas.Exec.Execution.EventFrameBase
public import Lemmas.Exec.Execution.EventFrameSource
import Mathlib.Tactic.FinCases
public import Tactics.PccClose
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Step.Combinators
public import Kernels.InklingRelDecode.Assumptions

/-! ## Ref.SoftmaxV5Ev -/

section

public section

/-! # The continuations of the softmax events (`Ref/SoftmaxV5Ev.lean`)

A site event of the softmax code either records undefined behaviour in the state it continues
with (a load whose bytes do not rebuild a value), or continues at the next pc with no pending
access and with every register outside the instruction's writes unchanged (`EvPost`). This holds
for every event kind of the softmax sites whatever their operands are, so the deferred machine
needs no address registers to cross a site. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame

noncomputable section

variable {L : Launch} {g : Nat}

/-- The continuation of a site event. -/
@[expose] def EvPost (t : TState) (W : List Nat) (u : TState) : Prop :=
  (∃ f, u.fault = some f) ∨
    (u.pc = t.pc + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
      ∀ r, r ∉ W → u.regs r = t.regs r)

/-- A plain scalar boundary: no pending access and no fault. -/
@[expose] def Plain (t : TState) : Prop := t.sub = 0 ∧ t.acc = [] ∧ t.fault = none

theorem setRegs_fields (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), (setRegs t ds vs).pc = t.pc ∧
      (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc ∧
      (setRegs t ds vs).fault = t.fault ∧
      ∀ r, r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | d :: ds, v :: vs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := setRegs_fields (setReg t d v) ds vs
    refine ⟨h1, h2, h3, h4, fun r hr => ?_⟩
    change (setRegs (setReg t d v) ds vs).regs r = t.regs r
    rw [h5 r (fun h => hr (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (by intro h; subst h; exact hr List.mem_cons_self) _ _

theorem evPost_next {t : TState} {W : List Nat} (hp : Plain t) : EvPost t W (PTX.next t) :=
  .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun _ _ => rfl⟩

theorem evPost_next_setRegs {t : TState} {W ds : List Nat} {vs : List Value} (hp : Plain t)
    (hd : ∀ r ∈ ds, r ∈ W) : EvPost t W (setRegs (PTX.next t) ds vs) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := setRegs_fields (PTX.next t) ds vs
  exact .inr ⟨h1, h2.trans hp.1, h3.trans hp.2.1, h4.trans hp.2.2,
    fun r hr => (h5 r (fun h => hr (hd r h))).trans rfl⟩

theorem evPost_next_setReg {t : TState} {W : List Nat} {d : Nat} {v : Value} (hp : Plain t)
    (hd : d ∈ W) : EvPost t W (PTX.next (setReg t d v)) :=
  .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun r hr =>
    Function.update_of_ne (by intro h; subst h; exact hr hd) _ _⟩

/-! ## Event kinds -/

theorem frame_widen {P : TState → Prop} {A : List Assumption} {pc : Nat} {m : Tmpl}
    (h : CallbackFrame P m) : CallbackFrame P (widenMbarScope A pc m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive m tx t count release scope =>
      cases release <;> cases scope <;> exact h
    case wait m parity k acquire scope =>
      cases acquire <;> cases scope <;> exact h
  · exact h

theorem frame_setMaxReg {t : TState} {W : List Nat} {inc : Bool} {n : Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (SetMaxNReg.tmpl t inc n) := by
  unfold SetMaxNReg.tmpl
  split
  · exact evPost_next hp
  · trivial

theorem frame_bar {t : TState} {W : List Nat} {a : Opnd} {n : Option Opnd} {mode : BarMode}
    (hp : Plain t) : CallbackFrame (EvPost t W) (barTmpl L g t a n mode) := by
  unfold barTmpl
  repeat' split
  all_goals first | trivial | exact evPost_next hp

theorem frame_shfl {t : TState} {W : List Nat} {mode : ShflMode} {d : Nat} {p : Option Nat}
    {a b c mask : Opnd} (hp : Plain t) (hd : d ∈ W) (hpw : ∀ q, p = some q → q ∈ W) :
    CallbackFrame (EvPost t W) (shflTmpl L g t mode d p a b c mask) := by
  cases p with
  | none =>
    unfold shflTmpl
    repeat' split
    all_goals first | trivial | exact fun _ _ => evPost_next_setReg hp hd
  | some q =>
    have hq := hpw q rfl
    unfold shflTmpl
    repeat' split
    all_goals try trivial
    intro recv ok
    refine .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun r hr => ?_⟩
    have h1 : r ≠ q := fun h => hr (h ▸ hq)
    have h2 : r ≠ d := fun h => hr (h ▸ hd)
    simp only [Option.some.injEq] at *
    subst_vars
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne h1, Function.update_of_ne h2]

theorem frame_load {A : List Assumption} {t : TState} {W : List Nat} {sp : Space} {nc : Bool}
    {w base : Nat} {off : Int} {d : Nat} (hp : Plain t) (hd : d ∈ W) :
    CallbackFrame (EvPost t W) (loadTmpl A L g t sp nc w [d] base off) := by
  have key : ∀ bs, EvPost t W (afterLoad t [d] bs) := by
    intro bs
    unfold afterLoad
    split
    · exact .inl ⟨_, rfl⟩
    · rename_i v _
      have hs : ¬ (t.sub + 1 < [d].length) := by simp [hp.1]
      simp only [hs, ↓reduceIte]
      obtain ⟨h1, -, -, h4, h5⟩ := setRegs_fields t [d] (t.acc ++ [v])
      exact .inr ⟨by simp, rfl, rfl, by simp [h4, hp.2.2], fun r hr => by
        simp only; exact h5 r (by simp only [List.mem_singleton]; intro h; subst h; exact hr hd)⟩
  unfold loadTmpl
  repeat' split
  all_goals trivial

theorem frame_store {t : TState} {W : List Nat} {sp : Space} {w base : Nat} {off : Int}
    {o : Opnd} (hp : Plain t) :
    CallbackFrame (EvPost t W) (storeTmpl L g t sp w base off [o]) := by
  have hs : ¬ (t.sub + 1 < [o].length) := by simp [hp.1]
  have key : EvPost t W (afterStore t [o]) := by
    unfold afterStore
    simp only [hs, ↓reduceIte]
    exact .inr ⟨rfl, rfl, hp.2.1, hp.2.2, fun _ _ => rfl⟩
  unfold storeTmpl
  repeat' split
  all_goals trivial

theorem frame_wait {A : List Assumption} {t : TState} {W : List Nat} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} (hp : Plain t) (hd : p ∈ W) :
    CallbackFrame (EvPost t W)
      (widenMbarScope A t.pc (tmaTmpl L g t (.mbarWait p base off par acq sc))) := by
  have inner : CallbackFrame (EvPost t W) (tmaTmpl L g t (.mbarWait p base off par acq sc)) := by
    simp only [tmaTmpl]
    apply ofExec_frame
    apply allOk_bind; intro m
    apply allOk_bind; intro q
    exact fun ok => evPost_next_setReg hp hd
  exact frame_widen inner

theorem frame_arrive {A : List Assumption} {t : TState} {W : List Nat} {base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t W)
      (widenMbarScope A t.pc (tmaTmpl L g t (.mbarArrive base off tx count cl rel sc none))) := by
  have inner : CallbackFrame (EvPost t W)
      (tmaTmpl L g t (.mbarArrive base off tx count cl rel sc none)) := by
    simp only [tmaTmpl]
    apply ofExec_frame
    split <;>
    · apply allOk_bind; intro m
      apply allOk_bind; intro x
      apply allOk_bind; intro n
      exact evPost_next hp
  exact frame_widen inner

theorem frame_tcLd {t : TState} {W ds : List Nat} {ta : Nat} {sh : TcShape} (hp : Plain t)
    (hd : ∀ r ∈ ds, r ∈ W) :
    CallbackFrame (EvPost t W) (tcTmpl L g t (.tcLd ds ta sh none)) := by
  cases sh with
  | packed16 s =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first
      | (apply allOk_bind; intro _)
      | (intro _; exact evPost_next_setRegs hp hd)
      | split
  | _ =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first
      | (apply allOk_bind; intro _)
      | (intro _; exact evPost_next_setRegs hp hd)
      | split

theorem frame_tcWaitLd {t : TState} {W : List Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (tcTmpl L g t .tcWaitLd) := by
  simp only [tcTmpl]
  apply ofExec_frame
  repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

theorem frame_tcWaitSt {t : TState} {W : List Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (tcTmpl L g t .tcWaitSt) := by
  simp only [tcTmpl]
  apply ofExec_frame
  repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

theorem frame_tcSt {t : TState} {W : List Nat} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hp : Plain t) : CallbackFrame (EvPost t W) (tcTmpl L g t (.tcSt ta ss sh)) := by
  cases sh with
  | packed16 s =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp
  | _ =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
