-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Glue
public import Lemmas.V5.Frame
import Lemmas.Protocol.CountNth
public import Lemmas.Protocol.NamedBarArrive
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.NamedBarEarlyMember
public import Lemmas.Protocol.NamedBarPhaseKeys
public import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.Tensor.BoxWrite
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Core.Values
public import Lemmas.Protocol.NamedBarExitCycle
public import Lemmas.Protocol.NamedBarLedger
public import Lemmas.Protocol.NamedBarReleased
public import Lemmas.Exec.Order.ReadSame
public import Lemmas.Protocol.FirstPublished
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Lemmas.Protocol.BarTable
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.Hw.Tensor.TensorAddress
public import Lemmas.Hw.Tensor.TensorReadSources
public import Lemmas.Hw.Tcgen05.TcSharedAddress
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Core.Tc.TcMmaSafety
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Lemmas.Hw.Cluster.Unit
import Lemmas.Hw.Tensor.TensorMulticast
import Lemmas.V5.Domain.Ops

/-! ## Lib.BarSchedule -/

section

public section

/-! # The rendezvous schedule of a data lane

A data thread meets the CTA barriers at these pcs in this order, not counting the optional
rescale rendezvous at 2326: the two startup syncs (12, 14), the setup sync (180), five syncs per
preloaded block, the two publication syncs (573, 575), four syncs per loop round (the first round
has only two), and the epilogue's two publication syncs and the final sync. `dataBar p lim t` is
the pc of the `t`-th, for `p` preloaded blocks and loop limit `lim`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The number of rendezvous of the loop, in the position counting of `Softmax.fixedCount`. -/
@[expose] def loopEnd (lim : Nat) : Nat := 4*lim + (if lim = 0 then 2 else 0)

/-- The `v`-th rendezvous of the preload blocks. -/
@[expose] def preloadBar (v : Nat) : Nat :=
  ([[192, 201, 212, 222, 227], [236, 243, 254, 264, 269], [278, 285, 296, 306, 311]].getD (v/5)
    []).getD (v%5) 0

/-- The four fixed rendezvous of a loop round, by position in the round. -/
@[expose] def roundBar (u : Nat) : Nat := [2241, 2251, 999, 1012].getD (u%4) 0

/-- The rendezvous after the preloads, by position `u` from the first publication sync. -/
@[expose] def dataTail (lim u : Nat) : Nat :=
  if u = 0 then 573
  else if u = 1 then 575
  else if u < loopEnd lim then roundBar u
  else if u = loopEnd lim then 2846
  else if u = loopEnd lim + 1 then 2849
  else 2850

@[expose] def dataBar (p lim t : Nat) : Nat :=
  if t < 3 then [12, 14, 180].getD t 0
  else if t < 3+5*p then preloadBar (t-3)
  else dataTail lim (t-(3+5*p))

theorem loopEnd_ge (lim : Nat) : 2 ≤ loopEnd lim := by
  unfold loopEnd
  split <;> omega

theorem dataBar_startup (p lim : Nat) :
    dataBar p lim 0 = 12 ∧ dataBar p lim 1 = 14 ∧ dataBar p lim 2 = 180 := by
  simp [dataBar]

theorem dataBar_block (p lim b j : Nat) (hb : b < p) (hj : j < 5) :
    dataBar p lim (3+5*b+j) = preloadBar (5*b+j) := by
  have h1 : ¬ 3+5*b+j < 3 := by omega
  have h2 : 3+5*b+j < 3+5*p := by omega
  have h3 : 3+5*b+j-3 = 5*b+j := by omega
  simp only [dataBar, h1, h2, h3, ↓reduceIte]

theorem dataBar_tail (p lim u : Nat) : dataBar p lim (3+5*p+u) = dataTail lim u := by
  have h1 : ¬ 3+5*p+u < 3 := by omega
  have h2 : ¬ 3+5*p+u < 3+5*p := by omega
  have h3 : 3+5*p+u-(3+5*p) = u := by omega
  simp only [dataBar, h1, h2, h3, ↓reduceIte]

theorem dataBar_publish (p lim : Nat) :
    dataBar p lim (3+5*p) = 573 ∧ dataBar p lim (3+5*p+1) = 575 := by
  have a := dataBar_tail p lim 0
  have b := dataBar_tail p lim 1
  simp only [Nat.add_zero] at a
  rw [a, b]
  simp [dataTail]

theorem dataBar_round (p lim i r : Nat) (hr : r < 4) (hi : i < lim) (h : 2 ≤ 4*i+r) :
    dataBar p lim (3+5*p+(4*i+r)) = roundBar r := by
  have e : loopEnd lim = 4*lim := by
    unfold loopEnd
    split <;> omega
  have h4 : ¬ 4*i+r = 0 := by omega
  have h5 : ¬ 4*i+r = 1 := by omega
  have h6 : 4*i+r < 4*lim := by omega
  have h7 : (4*i+r)%4 = r := by omega
  have h8 : r%4 = r := by omega
  simp only [dataBar_tail, dataTail, h4, h5, e, h6, ↓reduceIte, roundBar, h7, h8]

theorem dataBar_epilogue (p lim : Nat) :
    dataBar p lim (3+5*p+loopEnd lim) = 2846 ∧ dataBar p lim (3+5*p+loopEnd lim+1) = 2849 ∧
      dataBar p lim (3+5*p+loopEnd lim+2) = 2850 := by
  have := loopEnd_ge lim
  have a1 := dataBar_tail p lim (loopEnd lim)
  have a2 := dataBar_tail p lim (loopEnd lim+1)
  have a3 := dataBar_tail p lim (loopEnd lim+2)
  rw [← Nat.add_assoc] at a2 a3
  rw [a1, a2, a3]
  refine ⟨?_,?_,?_⟩ <;> unfold dataTail <;> (repeat' split) <;> (first | rfl | omega)

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WideBits -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The sign extension of a 32-bit word to 64 bits, as a natural number. -/
@[expose] def sx (n : Nat) := n % 2^32 + n % 2^32 / 2^31 * (2^64 - 2^32)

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

theorem sx_two : sx 2 = 2 := by decide

theorem ofInt_two : BitVec.ofInt 64 2 = BitVec.ofNat 64 2 := rfl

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

theorem sx_big {b : Nat} (hb : 2 ^ 31 ≤ b) (hb' : b < 2 ^ 32) : sx b = b + (2 ^ 64 - 2 ^ 32) := by
  have h1 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt hb'
  have h2 : b / 2 ^ 31 = 1 := by omega
  unfold sx
  rw [h1, h2]
  simp

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.Thread5 -/

section

public section

/-! # The thread machine of a kernel with roles, over V5 site machines

Every thread runs a first machine `P` (the startup) and then the role its exit selects. The
exit is gated: `enterOf d` is the entry an exit state passes to and `sel r d` the role that
state enters, or `none`, in which case the thread enters the entry's stub (`stop`, a machine
that stops at its first event). `roleThread P R pcOf enterOf sel cls` is the `branch` of `P` and
`withStubs R pcOf` along `gatedExit enterOf sel`, with the ghost ledger of the classes `cls`.

It is sound (`roleThread_sound`) from the start of `P`, the steps of `P` at its states that are
not exits, the steps of every role, that every entry's first instruction is an unguarded event
instruction (`StubSite`), that an exit state sits at its entry's first pc (`hstub`) and one
hand-off per role (`hrole`). The states, successors and invariants are those of the register-table
the original role machine, so the two machines have the same frame. -/

namespace PTX.Kernels.InklingRelDecode.Proof.T5
open PTX PTX.V5

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- The first instruction of an entry is an unguarded event instruction. -/
@[expose] def StubSite (K : Kernel) (pc : Nat) : Bool :=
  match K.code[pc]? with
  | some ins => !ins.op.isLocal && ins.guard.isNone
  | none => false

/-- A machine that stops at its first event, at `pc`. -/
@[expose, reducible] def stop (K : Kernel) (A : List Assumption) (L : Launch) (g pc : Nat) :
    SiteMachine .deferred K A L g where
  D := Unit
  init := ()
  pc := fun _ => pc
  AtD := fun _ t => t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none
  atD_pc := fun h => h.1
  atD_fault := fun h => h.2.2.2
  guardOk_sound := fun _ hg => by subst hg; rfl
  inv := fun _ => True
  next := fun _ _ => some none

theorem stop_steps {pc : Nat} (h : StubSite K pc = true) (d : Unit) :
    (stop K A L g pc).StepAt d where
  site := fun _ => by
    unfold StubSite at h
    split at h
    · rename_i ins hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.isNone_iff_eq_none] at h
      exact ⟨ins, hc, h.1, h.2⟩
    · exact absurd h Bool.false_ne_true
  step := fun _ _ _ _ _ => .inl (.inl rfl)

/-- The roles with stubs: a role `i` is its machine, an entry `r` the stub at its first pc. -/
@[expose, reducible] def withStubs {ι E : Type} (R : ι → SiteMachine .deferred K A L g)
    (pcOf : E → Nat) : ι ⊕ E → SiteMachine .deferred K A L g
  | .inl i => R i
  | .inr r => stop K A L g (pcOf r)

/-- The gated exits: an exit state with entry `r` enters the role `sel r d` when there is one,
else the stub of `r`. -/
@[expose] def gatedExit {D ι E : Type} (enterOf : D → Option E) (sel : E → D → Option ι)
    (d : D) : Option (ι ⊕ E) :=
  (enterOf d).map fun r => match sel r d with
    | some i => .inl i
    | none => .inr r

theorem gatedExit_none {D ι E : Type} {enterOf : D → Option E} {sel : E → D → Option ι}
    {d : D} : gatedExit enterOf sel d = none ↔ enterOf d = none := by
  simp [gatedExit]

/-- **The thread machine of a kernel with roles.** -/
@[expose, reducible] def roleThread (P : SiteMachine .deferred K A L g) {ι E : Type}
    (R : ι → SiteMachine .deferred K A L g) (pcOf : E → Nat) (enterOf : P.D → Option E)
    (sel : E → P.D → Option ι) {κ : Type} (cls : κ → Event → Bool) :
    SiteMachine .deferred K A L g :=
  (SiteMachine.branch P (withStubs R pcOf) (gatedExit enterOf sel)).counted cls

variable {P : SiteMachine .deferred K A L g} {ι E : Type} {R : ι → SiteMachine .deferred K A L g}
  {pcOf : E → Nat} {enterOf : P.D → Option E} {sel : E → P.D → Option ι}

/-- The hand-offs of a branch with stubs and gates, from one hand-off per role. -/
theorem handoff_gated
    (hstub : ∀ d r, enterOf d = some r → P.inv d → P.pc d = pcOf r ∧ P.sub d = 0 ∧ P.acc d = [])
    (hsub : ∀ {d t}, P.AtD d t → t.sub = P.sub d ∧ t.acc = P.acc d)
    (hrole : ∀ d r i t, enterOf d = some r → sel r d = some i → P.AtD d t → P.inv d →
      (R i).AtD (R i).init t ∧ (R i).inv (R i).init) :
    SiteMachine.Handoff P (withStubs R pcOf) (gatedExit enterOf sel) := by
  intro d j t hx hat hinv
  cases he : enterOf d with
  | none => simp [gatedExit, he] at hx
  | some r =>
    simp only [gatedExit, he, Option.map_some, Option.some.injEq] at hx
    cases hs : sel r d with
    | some i =>
      rw [hs] at hx
      subst hx
      exact hrole d r i t he hs hat hinv
    | none =>
      rw [hs] at hx
      subst hx
      obtain ⟨hpc, hs0, ha0⟩ := hstub d r he hinv
      obtain ⟨hs1, ha1⟩ := hsub hat
      exact ⟨⟨(P.atD_pc hat).trans hpc, hs1.trans hs0, ha1.trans ha0, P.atD_fault hat⟩, trivial⟩

/-- **The thread machine of a kernel with roles is sound.** -/
theorem roleThread_sound {κ : Type} (cls : κ → Event → Bool)
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ P.Good (some P.init) t)
    (hP : ∀ d, enterOf d = none → P.StepAt d) (hR : ∀ i d, (R i).StepAt d)
    (hpcs : ∀ r, StubSite K (pcOf r) = true)
    (hstub : ∀ d r, enterOf d = some r → P.inv d → P.pc d = pcOf r ∧ P.sub d = 0 ∧ P.acc d = [])
    (hsub : ∀ {d t}, P.AtD d t → t.sub = P.sub d ∧ t.acc = P.acc d)
    (hrole : ∀ d r i t, enterOf d = some r → sel r d = some i → P.AtD d t → P.inv d →
      (R i).AtD (R i).init t ∧ (R i).inv (R i).init) :
    (roleThread P R pcOf enterOf sel cls).Sound :=
  SiteMachine.counted_sound (SiteMachine.branch_sound hstart
    (fun d hx => hP d (gatedExit_none.mp hx))
    (fun j d => match j with
      | .inl i => hR i d
      | .inr r => stop_steps (hpcs r) d)
    (handoff_gated hstub hsub hrole))


section Steps
variable {mode : SafetyMode} {P : SiteMachine mode K A L g} {ι : Type}
  {R : ι → SiteMachine mode K A L g} {exit : P.D → Option ι}

/-- A continuing step of a branch from its head. -/
theorem branch_inl_some {d : P.D} {e : Event} {x : (SiteMachine.branch P R exit).D}
    (h : (SiteMachine.branch P R exit).next (.inl d) e = some (some x)) :
    ∃ d', P.next d e = some (some d') ∧ x = SiteMachine.enter P R exit d' := by
  change (P.next d e).map (Option.map _) = _ at h
  rcases hP : P.next d e with _ | _ | d' <;> rw [hP] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

/-- A continuing step of a branch inside a role. -/
theorem branch_inr_some {i : ι} {d : (R i).D} {e : Event} {x : (SiteMachine.branch P R exit).D}
    (h : (SiteMachine.branch P R exit).next (.inr ⟨i, d⟩) e = some (some x)) :
    ∃ d', (R i).next d e = some (some d') ∧ x = .inr ⟨i, d'⟩ := by
  change ((R i).next d e).map (Option.map _) = _ at h
  rcases hR : (R i).next d e with _ | _ | d' <;> rw [hR] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

variable {back : (i : ι) → (R i).D → Option P.D}

/-- A continuing step of a loop from its head. -/
theorem loop_inl_some {d : P.D} {e : Event} {x : (SiteMachine.loop P R exit back).D}
    (h : (SiteMachine.loop P R exit back).next (.inl d) e = some (some x)) :
    ∃ d', P.next d e = some (some d') ∧ x = SiteMachine.enter P R exit d' := by
  change (P.next d e).map (Option.map _) = _ at h
  rcases hP : P.next d e with _ | _ | d' <;> rw [hP] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

/-- A continuing step of a loop inside a role. -/
theorem loop_inr_some {i : ι} {d : (R i).D} {e : Event} {x : (SiteMachine.loop P R exit back).D}
    (h : (SiteMachine.loop P R exit back).next (.inr ⟨i, d⟩) e = some (some x)) :
    ∃ d', (R i).next d e = some (some d') ∧ x = SiteMachine.backEnter P R exit back i d' := by
  change ((R i).next d e).map (Option.map _) = _ at h
  rcases hR : (R i).next d e with _ | _ | d' <;> rw [hR] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

end Steps

end

end PTX.Kernels.InklingRelDecode.Proof.T5

end

end

/-! ## Lib.Strict5 -/

section

public section

/-! # Strict windows of a V5 site machine, with a fact of the lane's own states

`StepForQP C Q P Wf d e`: the strict step obligation of the state `d` for the event `e` under the
invariant `Q` of the concrete state, the well-formedness `Wf` of the event and a fact `P` of the
state right after the event (a fact the lane's own states have, such as an ideal rule not
declining). Unlike `V5.SiteMachine.StepForQ` the step always lands: a window's states do not stop
following the thread on a continuing event.

`strictQP_from`: the strict chain along a run whose positions carry `P` after each event
(`PosStep`).
`LaneAt`/`LanePos`: the states of a lane's own run. `window_end`: from a concrete state with the
invariant at the event `k0` of a lane, the state and the stop state at every later event `k0 + n`
of the window. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Strict5
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- The strict step obligation with a fact `P` of the state after the event. -/
@[expose] def StepForQP (C : SiteMachine mode K A L g) (Q P : TState → Prop) (Wf : Event → Prop)
    (d : C.D) (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins → Q t →
    Wf e → Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → P u →
    ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
      C.AtD d' t' ∧ C.inv d' ∧ Q t'

/-! ## Glue -/

section Glue
variable {P0 : SiteMachine mode K A L g} {ι : Type} {R : ι → SiteMachine mode K A L g}
  {exit : P0.D → Option ι} {Q P : TState → Prop} {Wf : Event → Prop}

theorem branch_inr {i : ι} {d : (R i).D} {e : Event} (h : StepForQP (R i) Q P Wf d e) :
    StepForQP (SiteMachine.branch P0 R exit) Q P Wf (.inr ⟨i, d⟩) e := by
  intro t u ins hat hinv hc hq hw hf hp
  obtain ⟨d', t', hn, hl, ha, hi, hq'⟩ := h ins hat hinv hc hq hw hf hp
  exact ⟨.inr ⟨i, d'⟩, t', by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl, ha, hi, hq'⟩

theorem branch_inl {d : P0.D} {e : Event} (h : exit d = none → StepForQP P0 Q P Wf d e)
    (hglue : SiteMachine.Handoff P0 R exit) :
    StepForQP (SiteMachine.branch P0 R exit) Q P Wf (.inl d) e := by
  intro t u ins hat hinv hc hq hw hf hp
  obtain ⟨d', t', hn, hl, ha, hi, hq'⟩ := h hinv.2 ins hat hinv.1 hc hq hw hf hp
  obtain ⟨h1, h2⟩ := SiteMachine.atD_enter hglue ha hi
  exact ⟨SiteMachine.enter P0 R exit d', t', by show (P0.next d e).map _ = _; rw [hn]; rfl, hl,
    h1, h2, hq'⟩

theorem counted {C : SiteMachine mode K A L g} {κ : Type} {cls : κ → Event → Bool} {d : C.D}
    {e : Event} (h : StepForQP C Q P Wf d e) (n : κ → Nat) :
    StepForQP (C.counted cls) Q P Wf (d, n) e := by
  intro t u ins hat hinv hc hq hw hf hp
  obtain ⟨d', t', hn, hl, ha, hi, hq'⟩ := h ins hat hinv hc hq hw hf hp
  exact ⟨(d', SiteMachine.bump cls n e), t', by rw [SiteMachine.counted_next, hn]; rfl, hl, ha,
    hi, hq'⟩

end Glue

/-! ## The strict chain -/

/-- The position invariant is kept by an event of the run and gives `P` after it. -/
@[expose] def PosStep (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat)
    (Pr : TState → List Event → Prop) (P : TState → Prop) : Prop :=
  ∀ {t t1 t2 : TState} {e0 : Event} {rest : List Event}, Pr t (e0 :: rest) →
    Relation.ReflTransGen (Tau K A L g) t t1 → EStep K A L g t1 e0 (some t2) →
    Pr t2 rest ∧ P t2

variable {C : SiteMachine mode K A L g}

/-- **The strict chain**: from a concrete state of `d` with the invariant, the machine follows
every event of the run strictly; before event `n` it is at a concrete state with the invariant. -/
theorem strictQP_from (hS : ∀ d, C.StepAt d) {Q P : TState → Prop} {Wf : Event → Prop}
    {Ok : C.D → Prop} {Pr : TState → List Event → Prop}
    (hQ : ∀ d e, Ok d → StepForQP C Q P Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → C.next d e = some (some d') → Ok d')
    (hP : PosStep K A L g Pr P) {t : TState} {es : List Event} {o : Option TState}
    (hr : Run K A L g t es o) :
    Pr t es → ∀ {n : Nat} {d : C.D} {e' : Event}, Ok d →
      (∃ t1, Relation.ReflTransGen (Tau K A L g) t t1 ∧ C.AtD d t1 ∧ C.inv d ∧ Q t1) →
      (∀ e ∈ es.take n, Wf e) → es[n]? = some e' →
      ∃ dn, C.toMachine.after (some d) (es.take n) = some (some dn) ∧ Ok dn ∧
        ∃ t0 t1 o', Run K A L g t (es.take n) (some t0) ∧
          Relation.ReflTransGen (Tau K A L g) t0 t1 ∧ C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧
          EStep K A L g t1 e' o' := by
  induction hr with
  | nil t => intro _ n d e' _ _ _ h; simp at h
  | @step t t1 t2 e0 rest o hl he hrest ih =>
    intro hPr n d e' hOkd hland hW hn
    obtain ⟨hPr2, hP2⟩ := hP hPr hl he
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he)
      (SiteMachine.stops_of_atD hS ha1 hi1)
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨d, rfl, hOkd, _, _, _, .nil _, hl, ha1, hi1, hq1, he⟩
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons, forall_eq_or_imp] at hW
      simp only [List.getElem?_cons_succ] at hn
      obtain ⟨hW0, hW⟩ := hW
      obtain ⟨ins, hc, hf⟩ := SiteMachine.fired_of_atD hS ha1 hi1 he
      obtain ⟨d1, t', hn1, hl', ha', hi', hq'⟩ := hQ d e0 hOkd ins ha1 hi1 hc hq1 hW0 hf hP2
      obtain ⟨dn, hafter, hokn, s0, s1, o', hrun, hrest'⟩ :=
        ih hPr2 (hOk d e0 d1 hOkd hW0 hn1) ⟨t', hl', ha', hi', hq'⟩ hW hn
      refine ⟨dn, ?_, hokn, s0, s1, o', ?_, hrest'⟩
      · simp only [List.take_succ_cons]
        change (C.next d e0).bind _ = _
        rw [hn1]
        exact hafter
      · simp only [List.take_succ_cons]
        exact .step hl he hrun
  | @last t t1 e hl he =>
    intro _ n d e' hOkd hland _ hn
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he)
      (SiteMachine.stops_of_atD hS ha1 hi1)
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨d, rfl, hOkd, _, _, _, .nil _, hl, ha1, hi1, hq1, he⟩
    | succ n => simp at hn

/-! ## Lanes -/

/-- A state between two events of the thread `g` of the execution `X`. -/
@[expose] def LaneAt (K : Kernel) (A : List Assumption) (L : Launch) (X : Execution) (g : Nat)
    (t : TState) : Prop :=
  ∃ k t0, Run K A L g {} ((X.tr g).take k) (some t0) ∧ Relation.ReflTransGen (Tau K A L g) t0 t

/-- The position invariant of the lane's run: the remaining events are the trace after `k`. -/
@[expose] def LanePos (K : Kernel) (A : List Assumption) (L : Launch) (X : Execution) (g : Nat)
    (t : TState) (es : List Event) : Prop :=
  ∃ k t0, Run K A L g {} ((X.tr g).take k) (some t0) ∧ es = (X.tr g).drop k ∧
    Relation.ReflTransGen (Tau K A L g) t0 t

/-- A run that goes on with one more event. -/
theorem run_snoc : ∀ {t u s u' : TState} {l : List Event} {e : Event},
    Run K A L g t l (some u) → Relation.ReflTransGen (Tau K A L g) u s →
      EStep K A L g s e (some u') → Run K A L g t (l ++ [e]) (some u')
  | t, u, s, u', [], e, hr, hs, he => by
    cases hr
    exact .step hs he (.nil _)
  | t, u, s, u', e0 :: l, e, hr, hs, he => by
    cases hr with
    | step hl he' hr' => exact .step hl he' (run_snoc hr' hs he)

/-- A run of a concatenation splits at a state. -/
theorem run_split : ∀ {t : TState} {l1 l2 : List Event} {o : Option TState},
    Run K A L g t (l1 ++ l2) o → l2 ≠ [] →
      ∃ u, Run K A L g t l1 (some u) ∧ Run K A L g u l2 o
  | t, [], l2, o, h, _ => ⟨t, .nil t, h⟩
  | t, e :: l1, l2, o, h, hne => by
    generalize hx : (e :: l1) ++ l2 = x at h
    cases h with
    | nil => simp at hx
    | step hl he hr =>
      simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨u, h1, h2⟩ := run_split hr hne
      exact ⟨u, .step hl he h1, h2⟩
    | last hl he =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hx
      exact absurd hx.2.2 hne

/-- Runs compose. -/
theorem run_append {t u : TState} {l1 l2 : List Event} {o : Option TState}
    (h1 : Run K A L g t l1 (some u)) (h2 : Run K A L g u l2 o) : Run K A L g t (l1 ++ l2) o := by
  generalize hs : (some u : Option TState) = s at h1
  induction h1 with
  | nil t => cases hs; exact h2
  | step hl he _ ih => exact .step hl he (ih hs)
  | last hl he => cases hs

variable {X : Execution}

theorem lanePos_step {P : TState → Prop} (hP : ∀ t, LaneAt K A L X g t → P t) :
    PosStep K A L g (LanePos K A L X g) P := by
  intro t t1 t2 e0 rest ⟨k, t0, hr, hes, hl0⟩ hl he
  have hdrop : (X.tr g).drop k = e0 :: rest := hes.symm
  have hk : (X.tr g)[k]? = some e0 := by
    have h0 : ((X.tr g).drop k)[0]? = some e0 := by rw [hdrop]; rfl
    simpa using h0
  have hr' : Run K A L g {} ((X.tr g).take (k + 1)) (some t2) := by
    rw [List.take_add_one, hk]
    exact run_snoc hr (hl0.trans hl) he
  refine ⟨⟨k + 1, t2, hr', ?_, .refl⟩, hP t2 ⟨k + 1, t2, hr', .refl⟩⟩
  rw [← List.drop_drop, hdrop]
  rfl

/-- **The end of a strict window of a lane**: from a concrete state of the state before the
event `k0` with the invariant, the machine's state before every later event `k0 + n` is a
concrete state with the invariant, at the stop state that fires the event. -/
theorem window_end {C : ∀ g, SiteMachine mode K A L g} {mem0 : Mem0}
    (hC : ∀ g < L.threads, ∀ d, (C g).StepAt d) (hX : Consistent L K A mem0 X) {g : Nat}
    {Q P : TState → Prop} {Wf : Event → Prop} {Ok : (C g).D → Prop}
    (hP : ∀ t, LaneAt K A L X g t → P t)
    (hQ : ∀ d e, Ok d → StepForQP (C g) Q P Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → (C g).next d e = some (some d') → Ok d')
    {k0 n : Nat} {dk0 : (C g).D} (h0 : V5.Frame.stateAt C X g k0 = some (some dk0))
    (hOk0 : Ok dk0)
    (hQ0 : ∀ t0, Run K A L g {} ((X.tr g).take k0) (some t0) →
      ∃ t1, Relation.ReflTransGen (Tau K A L g) t0 t1 ∧ (C g).AtD dk0 t1 ∧ (C g).inv dk0 ∧
        Q t1)
    {e : Event} (he : X.get (g, k0 + n) = some e)
    (hW : ∀ j, k0 ≤ j → j < k0 + n → ∀ ej, X.get (g, j) = some ej → Wf ej) :
    ∃ σ, V5.Frame.stateAt C X g (k0 + n) = some (some σ) ∧ Ok σ ∧
      ∃ t0 t1 o', Run K A L g {} ((X.tr g).take (k0 + n)) (some t0) ∧
        Relation.ReflTransGen (Tau K A L g) t0 t1 ∧ (C g).AtD σ t1 ∧ (C g).inv σ ∧ Q t1 ∧
        EStep K A L g t1 e o' := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hlen : k0 + n < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hsplit : (X.tr g).take k0 ++ (X.tr g).drop k0 = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨t0, hr0, hr1⟩ := run_split hr (by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega)
  have hW' : ∀ ej ∈ ((X.tr g).drop k0).take n, Wf ej := by
    intro ej hej
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hej
    rw [List.getElem?_take] at hj
    split_ifs at hj with hjn
    rw [List.getElem?_drop] at hj
    exact hW (k0 + j) (by omega) (by omega) _ hj
  have hen : ((X.tr g).drop k0)[n]? = some e := by
    rw [List.getElem?_drop]
    exact he
  obtain ⟨dn, hafter, hokn, s0, t1, o', hrun, hl1, ha, hi, hq, hes⟩ :=
    strictQP_from (hC g hg) hQ hOk (lanePos_step hP) hr1 ⟨k0, t0, hr0, rfl, .refl⟩ hOk0
      (hQ0 t0 hr0) hW' hen
  have hs : V5.Frame.stateAt C X g (k0 + n) = some (some dn) := by
    unfold V5.Frame.stateAt at h0 ⊢
    rw [← List.take_append_drop k0 ((X.tr g).take (k0 + n)), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take]
    erw [Core.Machine.after_append, h0]
    rw [Nat.add_sub_cancel_left]
    exact hafter
  refine ⟨dn, hs, hokn, s0, t1, o', ?_, hl1, ha, hi, hq, hes⟩
  rw [← List.take_append_drop k0 ((X.tr g).take (k0 + n)), List.take_take,
    Nat.min_eq_left (by omega), List.drop_take]
  exact run_append hr0 (by simpa using hrun)

end
end PTX.Kernels.InklingRelDecode.Proof.Strict5

end
end

/-! ## Lib.BarOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.BarOrder
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

section
variable {L : Launch} {X : Execution}

/-- **A hand-off order**: for a pair `g ⇝ h` of `pair`, an event of `g` whose producer use `up` is
below the consumer use `uq` of an event of `h` happens before that event. -/
@[expose] def Handoff (L : Launch) (X : Execution)
    (pair : Nat → Nat → Prop) (up uq : EvId → Nat) :
    Prop :=
  ∀ g h e f, pair g h → f < (X.tr h).length → up (g, e) < uq (h, f) →
    baseCausality L X (g, e) (h, f)

namespace Handoff

/-- The events of a thread satisfying `P` up to and including position `e`. -/
theorem countP_take_succ_ge {P : Event → Bool} {es : List Event} {i e : Nat} {ev : Event}
    (hev : es[i]? = some ev) (hp : P ev = true) (hie : i ≤ e) :
    (es.take i).countP P + 1 ≤ (es.take (e + 1)).countP P := by
  have h1 : (es.take (i + 1)).countP P = (es.take i).countP P + 1 := by
    rw [List.take_add_one, hev, Option.toList_some, List.countP_append]
    simp [hp]
  have h2 := (List.take_sublist_take_left (l := es) (by omega : i + 1 ≤ e + 1)).countP_le
    (p := P)
  omega

variable {K : Kernel} {A : List Assumption} {mem0 : Mem0}

/-- **A named barrier's first `n` instances are a hand-off** (Inkling request L-m): as `of_bar`,
with the consumer's use capped at `n`, and of the barrier's schedule only that a participant that
exits has arrived at least `n` times (`hexit`), a fact about each thread's events up to its `n`-th
arrival. A kernel whose role choice reads a word written before an early CTA barrier uses it with
a first following stage that ignores the word, before the whole schedule is known. -/
theorem of_bar_upTo (hX : Consistent L K A mem0 X) {count : Option Nat} {p : Finset Nat} {id : Nat}
    (hS : NamedBar.Sources L X count p id) (hG : NamedBar.Shape L count p id)
    {syncs : Nat → Prop}
    (hsync : ∀ h j pc cnt mode, syncs h → X.get (h, j) = some ⟨pc, .bar id cnt mode⟩ →
      mode = .sync)
    (n : Nat)
    (hexit : ∀ g, g < L.threads → (g % L.block) / 32 ∈ p →
      (∃ j pc, X.get (g, j) = some ⟨pc, .exit⟩) →
      n ≤ (X.tr g).countP (Execution.isBarId id)) :
    Handoff L X (fun g h => SameCta L g h ∧ (g % L.block) / 32 ∈ p ∧ syncs h)
      (fun i => ((X.tr i.1).take (i.2 + 1)).countP (Execution.isBarId id))
      (fun i => min (((X.tr i.1).take i.2).countP (Execution.isBarId id)) n) := by
  rintro g h e f ⟨hsame, hpg, hsh⟩ hf hlt0
  simp only at hlt0
  have hlt : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) <
      ((X.tr h).take f).countP (Execution.isBarId id) := lt_of_lt_of_le hlt0 (Nat.min_le_left _ _)
  have hltn : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) < n :=
    lt_of_lt_of_le hlt0 (Nat.min_le_right _ _)
  set q := ((X.tr g).take (e + 1)).countP (Execution.isBarId id) with hq
  have hgt : g < L.threads := hsame.1
  have hht : h < L.threads := hsame.2.1
  -- the consumer's barrier of ordinal `q`
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id)
    (show q + 1 ≤ ((X.tr h).take f).countP (Execution.isBarId id) by omega)
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (h, j) = some ev := by
    change (X.tr h)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    have hmj := hsync h j pcj cntj modej hsh hgetj
    subst hmj
    have hfb : X.IsBarrier (h, j) idj cntj pcj := hgetj
    have hph : (h % L.block) / 32 ∈ p := (hS.sync hfb hht).1
    -- the producer's arrival of the same ordinal
    obtain ⟨i, pci, mi, hbi, hci⟩ := hS.member_arrival_any hX hG hfb (by simp only; omega)
      (show g / L.block = h / L.block from hsame.2.2) hpg (by
        rintro hex
        have hall := hexit g hgt hpg hex
        have hge : q + 1 ≤ (X.tr g).countP (Execution.isBarId idj) := by omega
        obtain ⟨i, ev', hi, hbi, hci⟩ :=
          MbarRing.Slot.exists_nth_countP (Execution.isBarId idj) hge
        obtain ⟨pci, ki⟩ := ev'
        cases ki with
        | bar idi cnti modei =>
          simp only [Execution.isBarId, beq_iff_eq] at hbi
          subst hbi
          have hcnti := (hS (g, i) pci cnti ⟨modei, hi⟩ hgt).2
          subst hcnti
          exact ⟨i, pci, modei, hi, by simp only; omega⟩
        | _ => simp [Execution.isBarId] at hbi)
    simp only at hci
    have hiq : ((X.tr g).take i).countP (Execution.isBarId idj) = q := hci.trans hcj
    have hei : e < i := by
      by_contra hle
      have h1 := countP_take_succ_ge (P := Execution.isBarId idj) (es := X.tr g) (e := e) hbi
        (by simp [Execution.isBarId]) (by omega)
      rw [hiq, ← hq] at h1
      omega
    exact NamedBar.Sources.arrive_sync_baseCausality hX hS hG hsame hbi hfb (by omega)
      (by omega) hei hjf hf
  | _ => simp [Execution.isBarId] at hbj

end Handoff

end

section
variable {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
  [Fact K.NoBarArrive]

/-- **The first `N + 1` instances of a barrier hand off from its participants to its `bar.sync`
participants** of one CTA: an event of `g` whose producer use (the barrier's arrivals up to and
including it) is at most `N` and below the consumer use of an event of `h` (the arrivals before
it) happens before that event. -/
theorem Handoff.of_barEarly (hX : Consistent L K A mem0 X) {n : Nat} (hn : 0 < n)
    {count : Option Nat} (hcount : CtaBarrier.target L.block count = .ok n) {p : Finset Nat}
    (hcard : p.card = n) (hbound : ∀ w ∈ p, w < L.block / 32) {id N : Nat} (hid : id < 16)
    (hS : NamedBar.EarlySources L X count p id N)
    (hexit : ∀ g, g < L.threads → (g % L.block) / 32 ∈ p → ∀ j pc,
      X.get (g, j) = some ⟨pc, .exit⟩ →
      N + 1 ≤ ((X.tr g).take j).countP (Execution.isBarId id))
    {g h e f : Nat} (hsame : SameCta L g h) (hpg : (g % L.block) / 32 ∈ p)
    (hf : f < (X.tr h).length)
    (hlt : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) <
      ((X.tr h).take f).countP (Execution.isBarId id))
    (hle : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) ≤ N) :
    baseCausality L X (g, e) (h, f) := by
  set q := ((X.tr g).take (e + 1)).countP (Execution.isBarId id) with hq
  have hgt : g < L.threads := hsame.1
  have hht : h < L.threads := hsame.2.1
  -- the consumer's barrier of ordinal `q`
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id)
    (show q + 1 ≤ ((X.tr h).take f).countP (Execution.isBarId id) by omega)
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (h, j) = some ev := by
    change (X.tr h)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    have hsrc := hS (h, j) pcj cntj ⟨modej, hgetj⟩ hht (by dsimp only; omega)
    obtain ⟨-, hcnt⟩ := hsrc
    rw [hcnt] at hgetj
    have hmode : modej = .sync := by
      cases modej with
      | sync => rfl
      | arrive => exact absurd hgetj (Consistent.noBarArrive (Fact.out) hX _ _ _ _)
    subst hmode
    have hfb : X.IsBarrier (h, j) idj count pcj := hgetj
    obtain ⟨i, pci, hbi, hci⟩ := NamedBar.early_member_arrival (f := (h, j)) hX hn hcount hcard
      hbound hid hS hfb (by dsimp only; omega) (by dsimp only; omega)
      (show g / L.block = h / L.block from hsame.2.2) hpg (by
        rintro ⟨jx, pcx, hex⟩
        have hge : q + 1 ≤ ((X.tr g).take jx).countP (Execution.isBarId idj) := by
          have := hexit g hgt hpg jx pcx hex
          omega
        obtain ⟨i, ev', hi, hbi, hci⟩ :=
          MbarRing.Slot.exists_nth_countP (Execution.isBarId idj) hge
        have hix : i < jx := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_take] at this
          omega
        rw [List.take_take, Nat.min_eq_left hix.le] at hci
        have hgeti : X.get (g, i) = some ev' := by
          change (X.tr g)[i]? = some ev'
          rw [← hi, List.getElem?_take, ite_eq_left hix]
        obtain ⟨pci, ki⟩ := ev'
        cases ki with
        | bar idi cnti modei =>
          simp only [Execution.isBarId, beq_iff_eq] at hbi
          subst hbi
          have hcnti := (hS (g, i) pci cnti ⟨modei, hgeti⟩ hgt (by dsimp only; omega)).2
          rw [hcnti] at hgeti
          have hmi : modei = .sync := by
            cases modei with
            | sync => rfl
            | arrive => exact absurd hgeti (Consistent.noBarArrive (Fact.out) hX _ _ _ _)
          subst hmi
          exact ⟨i, pci, hgeti, by dsimp only; omega⟩
        | _ => simp [Execution.isBarId] at hbi)
    simp only at hci
    have hiq : ((X.tr g).take i).countP (Execution.isBarId idj) = q := hci.trans hcj
    have hei : e < i := by
      by_contra hle'
      have h1 := Handoff.countP_take_succ_ge (P := Execution.isBarId idj) (es := X.tr g) (e := e)
        hbi (by simp [Execution.isBarId]) (by omega)
      rw [hiq, ← hq] at h1
      omega
    exact NamedBar.early_same_ordinal_baseCausality hX hn hcount hcard hbound hid hS hsame hbi hfb
      (by omega) (hiq.trans hcj.symm) (by omega) hei hjf hf
  | _ => simp [Execution.isBarId] at hbj

end

section
variable {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption} {mem0 : Mem0}

namespace Handoff

/-- **A named barrier is a hand-off at every instance** when every exiting participant made the
arrivals its CTA passed. -/
theorem of_bar_exits (hX : Consistent L K A mem0 X) {count : Option Nat} {p : Finset Nat}
    {id : Nat} (hS : NamedBar.Sources L X count p id) (hG : NamedBar.Shape L count p id)
    {syncs : Nat → Prop}
    (hsync : ∀ h j pc cnt mode, syncs h → X.get (h, j) = some ⟨pc, .bar id cnt mode⟩ →
      mode = .sync)
    (hexits : ∀ (f : EvId) pc cnt g, X.IsBarrier f id cnt pc → f.2 + 1 < (X.tr f.1).length →
      g / L.block = f.1 / L.block → (g % L.block) / 32 ∈ p →
      (∃ j pcx, X.get (g, j) = some ⟨pcx, .exit⟩) → ∃ i pc' m,
        X.get (g, i) = some ⟨pc', .bar id count m⟩ ∧
        ((X.tr g).take i).countP (Execution.isBarId id) =
          ((X.tr f.1).take f.2).countP (Execution.isBarId id)) :
    Handoff L X (fun g h => SameCta L g h ∧ (g % L.block) / 32 ∈ p ∧ syncs h)
      (fun i => ((X.tr i.1).take (i.2 + 1)).countP (Execution.isBarId id))
      (fun i => ((X.tr i.1).take i.2).countP (Execution.isBarId id)) := by
  rintro g h e f ⟨hsame, hpg, hsh⟩ hf hlt
  simp only at hlt
  set q := ((X.tr g).take (e + 1)).countP (Execution.isBarId id) with hq
  have hgt : g < L.threads := hsame.1
  have hht : h < L.threads := hsame.2.1
  -- the consumer's barrier of ordinal `q`
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id)
    (show q + 1 ≤ ((X.tr h).take f).countP (Execution.isBarId id) by omega)
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (h, j) = some ev := by
    change (X.tr h)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    have hmj := hsync h j pcj cntj modej hsh hgetj
    subst hmj
    have hfb : X.IsBarrier (h, j) idj cntj pcj := hgetj
    have hph : (h % L.block) / 32 ∈ p := (hS.sync hfb hht).1
    -- the producer's arrival of the same ordinal
    obtain ⟨i, pci, mi, hbi, hci⟩ := hS.member_arrival_any hX hG hfb (by simp only; omega)
      (show g / L.block = h / L.block from hsame.2.2) hpg
      (hexits (h, j) pcj cntj g hfb (by simp only; omega) hsame.2.2 hpg)
    simp only at hci
    have hiq : ((X.tr g).take i).countP (Execution.isBarId idj) = q := hci.trans hcj
    have hei : e < i := by
      by_contra hle
      have h1 := countP_take_succ_ge (P := Execution.isBarId idj) (es := X.tr g) (e := e) hbi
        (by simp [Execution.isBarId]) (by omega)
      rw [hiq, ← hq] at h1
      omega
    exact NamedBar.Sources.arrive_sync_baseCausality hX hS hG hsame hbi hfb (by omega)
      (by omega) hei hjf hf
  | _ => simp [Execution.isBarId] at hbj

end Handoff

end

namespace Phase
open PTX CtaBarrier NamedBar
noncomputable section

variable {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
  {D : Finset Nat} {cD : Option Nat} {start id nD : Nat} [hK : Fact K.NoBarArrive]

/-- The group of instance `q`: the CTA's whole block below `start`, `D` from `start` on. -/
@[expose] def PhGroup (L : Launch) (D : Finset Nat) (start q : Nat) : Finset Nat :=
  if q < start then Finset.range (warps L.block) else D

/-- **A thread of the loop group has the arrival of every ordinal a loop thread passed**: from the
release of the passed arrival's generation when the thread never exits, from `hexited` when it
exits. -/
theorem D_member_arrival (hX : Consistent L K A mem0 X) (hS : PhSources L X D cD start id)
    (hD : D ⊆ Finset.range (warps L.block)) (hcard : D.card = nD) (hnD : nD ≠ warps L.block)
    (hcD : target L.block cD = .ok nD) {f : EvId} {pc : Nat} {cnt : Option Nat}
    (hf : X.IsBarrier f id cnt pc) (hpassed : f.2 + 1 < (X.tr f.1).length)
    (hwf : (f.1 % L.block) / 32 ∈ D) {g : Nat} (hcta : g / L.block = f.1 / L.block)
    (hw : (g % L.block) / 32 ∈ D)
    (hexited : (∃ j pcx, X.get (g, j) = some ⟨pcx, .exit⟩) →
      ∃ i pc' cnt', X.IsBarrier (g, i) id cnt' pc' ∧
        ((X.tr g).take i).countP (Execution.isBarId id) =
          ((X.tr f.1).take f.2).countP (Execution.isBarId id)) :
    ∃ i pc' cnt', X.IsBarrier (g, i) id cnt' pc' ∧
      ((X.tr g).take i).countP (Execution.isBarId id) =
        ((X.tr f.1).take f.2).countP (Execution.isBarId id) := by
  by_cases hex : ∃ j pcx, X.get (g, j) = some ⟨pcx, .exit⟩
  · exact hexited hex
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpassed
  have hkeq := D_arrival_key hX hS hD hcard hnD hcD hf hwf (CtaBarK.arrival hkf)
  have hfg : f.1 < L.threads := hkf.1
  have hb0 : 0 < L.block := block_pos_of_thread_lt hfg
  have hc : f.1 / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb0).mpr hfg
  set c := f.1 / L.block with hcdef
  set φ := ((X.tr f.1).take f.2).countP (Execution.isBarId id) with hφ
  have hid : key % 16 = id := by
    obtain ⟨count', pc'', he'⟩ := hkf.2.1
    exact (Kind.bar.inj (Event.mk.inj (Option.some.inj (he'.symm.trans hf))).2).1
  have hmod : (id + 16 * φ) % 16 = id := by omega
  have hdiv : (id + 16 * φ) / 16 = φ := by omega
  have hrel : Released L.block (X.barriers c) id φ := by
    unfold CtaBarDone at hdone
    rw [hkeq, hmod, hdiv] at hdone
    exact hdone
  obtain ⟨-, -, last, hlast⟩ := hX.ctaBar.2 c hc
  have hlt : φ < (last.slots id).generation := released_generation_lt hlast hrel
  have hthr : c * L.block + g % L.block = g := by
    rw [← hcta, Nat.mul_comm]
    exact Nat.div_add_mod g L.block
  have hlive : g % L.block ∉ last.exited := by
    intro hm
    obtain ⟨a, ha⟩ := run_exited_mem hlast hm
    obtain ⟨-, hy, pcx, hget⟩ := (hX.ctaBar.2 c hc).2.1 _ ha
    have hae : a = (c * L.block + g % L.block, a.2) := Prod.ext hy rfl
    rw [hthr] at hae
    exact hex ⟨a.2, pcx, hae ▸ hget⟩
  have hlocal : g % L.block < L.block := Nat.mod_lt _ hb0
  obtain ⟨i, cnt', lanes, e', hi, hmem, hord, -⟩ :=
    completed_D_record hD hcard hnD hcD (hS.protocol hX hc) hlast hlt hlocal hw hlive
  obtain ⟨s1, t1, hat, -⟩ := run_at_record hlast hi
  obtain ⟨-, hq2, -, ⟨pce, mode, hget⟩, hord', -⟩ :=
    record_ordinal hX hc hlast hi hat (q := (g % L.block, e')) hmem
  have hee : e'.1 = g := by
    simp only at hq2
    rw [hq2, hthr]
  have hbar : X.IsBarrier e' id cnt' pce := hX.isBarrier_of_arrival hK.out ⟨mode, hget⟩
  obtain ⟨e1, e2⟩ := e'
  simp only at hee
  subst hee
  exact ⟨e2, pce, cnt', hbar, hord'.symm.trans hord⟩

/-- The arrivals of ordinal below `start` are the whole block's, without a count. -/
theorem early (hS : PhSources L X D cD start id) (hblk : L.block % 32 = 0) {N : Nat}
    (hN : N < start) : EarlySources L X none (Finset.range (warps L.block)) id N := by
  intro e pc cnt hb hg hle
  have hb0 := block_pos_of_thread_lt hg
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_range, warps]
    have := Nat.mod_lt e.1 hb0
    omega
  · rcases hS e pc cnt hb hg with h | ⟨-, -, h⟩
    · exact h
    · omega

end
end Phase

section
variable {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
  [Fact K.NoBarArrive]

/-- The barrier event of ordinal `q` of a thread with more barrier events before position `f`. -/
theorem nth_bar {g f q id : Nat} (hlt : q + 1 ≤ ((X.tr g).take f).countP (Execution.isBarId id)) :
    ∃ j pc cnt md, j < f ∧ X.get (g, j) = some ⟨pc, .bar id cnt md⟩ ∧
      ((X.tr g).take j).countP (Execution.isBarId id) = q := by
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id) hlt
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (g, j) = some ev := by
    change (X.tr g)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    exact ⟨j, pcj, cntj, modej, hjf, hgetj, hcj⟩
  | _ => simp [Execution.isBarId] at hbj

/-- **The instances of a barrier with their own groups hand off from their participants to their
`bar.sync` participants** (the instances of `NamedBar.PhSources`): an event of `g` whose producer
use `q` (the barrier's events up to and including it) is at most `N` and below the consumer use of
an event of `h` of the same CTA happens before that event, when both threads are in instance `q`'s
group (`PhGroup`). -/
theorem Handoff.of_barPhased (hX : Consistent L K A mem0 X) {D : Finset Nat} {cD : Option Nat}
    {start id nD N : Nat} (hS : NamedBar.PhSources L X D cD start id)
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    (hblk : L.block % 32 = 0) (hid : id < 16)
    (hexit : ∀ g, g < L.threads → ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ →
      N + 1 ≤ ((X.tr g).take j).countP (Execution.isBarId id))
    {g h e f : Nat} (hsame : SameCta L g h) (hf : f < (X.tr h).length)
    (hlt : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) <
      ((X.tr h).take f).countP (Execution.isBarId id))
    (hle : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) ≤ N)
    (hpg : (g % L.block) / 32 ∈
      Phase.PhGroup L D start (((X.tr g).take (e + 1)).countP (Execution.isBarId id)))
    (hph : (h % L.block) / 32 ∈
      Phase.PhGroup L D start (((X.tr g).take (e + 1)).countP (Execution.isBarId id))) :
    baseCausality L X (g, e) (h, f) := by
  set q := ((X.tr g).take (e + 1)).countP (Execution.isBarId id) with hq
  have hgt : g < L.threads := hsame.1
  have hb0 := NamedBar.block_pos_of_thread_lt hgt
  by_cases hqs : q < start
  · -- an instance of the whole block
    have hn : 0 < CtaBarrier.warps L.block := by
      simp only [CtaBarrier.warps]; omega
    refine Handoff.of_barEarly hX hn rfl (Finset.card_range _) (fun w hw => ?_) hid
      (Phase.early hS hblk (N := min N (start - 1)) (by omega))
      (fun g hg _ j pc hx => le_trans (by omega) (hexit g hg j pc hx)) hsame
      (by simp only [Finset.mem_range, CtaBarrier.warps]; have := Nat.mod_lt g hb0; omega)
      hf hlt (by omega)
    simp only [Finset.mem_range, CtaBarrier.warps] at hw
    omega
  · -- an instance of the group `D`
    simp only [Phase.PhGroup, hqs, ite_false] at hpg hph
    obtain ⟨j, pcj, cntj, mdj, hjf, hgetj, hcj⟩ :=
      nth_bar (X := X) (g := h) (q := q) (f := f) (id := id) (by omega)
    have hmd : mdj = .sync := by
      cases mdj with
      | sync => rfl
      | arrive => exact absurd hgetj (Consistent.noBarArrive (Fact.out) hX _ _ _ _)
    subst hmd
    have hfb : X.IsBarrier (h, j) id cntj pcj := hgetj
    obtain ⟨i, pci, cnti, hbi, hci⟩ := Phase.D_member_arrival (f := (h, j)) hX hS hD hcard
      hnD hcD hfb (by dsimp only; omega) hph (show g / L.block = h / L.block from hsame.2.2) hpg
      (by
        rintro ⟨jx, pcx, hex⟩
        obtain ⟨i, pci, cnti, mdi, -, hgeti, hci⟩ :=
          nth_bar (X := X) (g := g) (q := q) (f := jx) (id := id)
          (by have := hexit g hgt jx pcx hex; omega)
        have hmi : mdi = .sync := by
          cases mdi with
          | sync => rfl
          | arrive => exact absurd hgeti (Consistent.noBarArrive (Fact.out) hX _ _ _ _)
        subst hmi
        exact ⟨i, pci, cnti, hgeti, by dsimp only; omega⟩)
    simp only at hci
    have hiq : ((X.tr g).take i).countP (Execution.isBarId id) = q := hci.trans hcj
    have hei : e < i := by
      by_contra hle'
      have h1 := Handoff.countP_take_succ_ge (P := Execution.isBarId id) (es := X.tr g) (e := e)
        hbi (by simp [Execution.isBarId]) (by omega)
      rw [hiq, ← hq] at h1
      omega
    exact NamedBar.D_same_ordinal_baseCausality hX hS hD hcard hnD hcD hsame hbi hfb
      (by omega) hpg hph (hiq.trans hcj.symm) hei hjf hf

end

end PTX.Kernels.InklingRelDecode.Proof.BarOrder

end
end

/-! ## Lib.KvFoot -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

noncomputable section
@[expose] def i32 (x : Nat) : Int := (BitVec.ofNat 32 x).toInt

/-- The copy a K/V tensor load into the CTA's window issues: the `kv_rows` map, the box origin
`(col, row)`, the destination and the barrier. -/
@[expose]
def kvCopySpec (Q : Params) (cta : Nat) (col row dst : Nat) (bar : Loc) : TensorCopy.Spec :=
  ⟨⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass, ![i32 col, i32 row], ⟨.shared, cta, dst⟩,
    none⟩, bar, false, .one⟩

/-- **Where a 64-column bf16 box with 128-byte swizzle writes** (as `TensorCopy.box_writeLoc`,
for any 2-byte format). -/
theorem box_writeLoc2 {s : TensorCopy.Spec} {R x y byte : Nat}
    (h0 : TensorTile.count s.descriptor.box 0 = 64) (hR : TensorTile.rows s.descriptor.box = R)
    (hfb : s.descriptor.format.bytes = 2) (hsw : s.descriptor.swizzle = .b128)
    (hx : x < 64) (hy : y < R) (hb : byte < 2) :
    TensorCopy.writeLoc s x y byte = some { s.sharedBase with
      addr := s.sharedBase.addr +
        TensorSwizzle.offset .b128 s.sharedBase.addr (128 * y + 2 * x + byte) } := by
  unfold TensorCopy.writeLoc TensorTransfer.slotAt
  rw [dite_eq_left (show x < TensorTile.count s.descriptor.box 0 by omega),
    dite_eq_left (show y < TensorTile.rows s.descriptor.box by omega),
    dite_eq_left (show byte < s.descriptor.format.bytes by omega), Option.map_some]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, h0, hfb, hsw, TensorTile.swizzleWidth]
  rw [show y * max (64 * 2) 128 + x * 2 + byte = 128 * y + 2 * x + byte by
    simp only [Nat.reduceMul, max_self]; ring]

/-- The destination interval uses only the descriptor. In particular it applies
before the source coordinates or their register values have been established. -/
theorem map_foot {spec : TensorCopy.Spec} {Q : Params}
    (desc : (⟨spec.outer, spec.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩)
    {x y z : Nat} {l : Loc} (h : TensorCopy.writeLoc spec x y z = some l) :
    l.space = spec.sharedBase.space ∧ l.cta = spec.sharedBase.cta ∧
    spec.sharedBase.addr ≤ l.addr ∧ l.addr < spec.sharedBase.addr + 8192 := by
  rcases spec with ⟨⟨n,d,origin,dst,rows⟩,bar,cluster,group⟩
  cases desc
  obtain ⟨hx,hy,hz⟩ := TensorCopy.writeLoc_bounds h
  simp [TensorTile.count, TensorTile.rows, TensorTile.rowsOf,
    TensorTile.step, TensorDescriptor.Format.bytes] at hx hy hz
  have byte : z < 2 := by omega
  rw [box_writeLoc2 (R := 64) (by simp [TensorTile.count, TensorTile.step])
    (by simp [TensorTile.rows,TensorTile.rowsOf,TensorTile.count,TensorTile.step])
    rfl rfl hx hy byte] at h
  cases Option.some.inj h
  have bound := TensorCopy.box_offset_lt (base := dst.addr) (R := 64) hx hy byte
  exact ⟨rfl,rfl,Nat.le_add_right ..,Nat.add_lt_add_left bound _⟩

/-- A K/V copy writes only its destination box. -/
theorem copy_foot (Q : Params) (cta col row dst : Nat) (bar : Loc) {x y z : Nat} {l : Loc}
    (h : TensorCopy.writeLoc (kvCopySpec Q cta col row dst bar) x y z = some l) :
    l.space = .shared ∧ l.cta = cta ∧ dst ≤ l.addr ∧ l.addr < dst + 8192 :=
  map_foot (Q := Q) rfl h

/-- **A KV copy writes each byte from one element** (moved from the first tree's
`Proof/Protocol/SxUCopy.lean`). -/
theorem kv_elem {Q : Params} {cta col row dst : Nat} {bar : Loc} {x y z x' y' z' : Nat} {l : Loc}
    (h1 : TensorCopy.writeLoc (kvCopySpec Q cta col row dst bar) x y z = some l)
    (h2 : TensorCopy.writeLoc (kvCopySpec Q cta col row dst bar) x' y' z' = some l) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hx, hy, hz⟩ := TensorCopy.writeLoc_bounds h1
  obtain ⟨hx', hy', hz'⟩ := TensorCopy.writeLoc_bounds h2
  have h0 : TensorTile.count (kvCopySpec Q cta col row dst bar).descriptor.box 0 = 64 := by
    simp [kvCopySpec, mapKv, TensorTile.count, TensorTile.step]
  have hR : TensorTile.rows (kvCopySpec Q cta col row dst bar).descriptor.box = 64 := by
    simp [kvCopySpec, mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step]
  have hfb : (kvCopySpec Q cta col row dst bar).descriptor.format.bytes = 2 := by
    simp [kvCopySpec, mapKv, TensorDescriptor.Format.bytes]
  have hsw : (kvCopySpec Q cta col row dst bar).descriptor.swizzle = .b128 := rfl
  rw [h0] at hx hx'
  rw [hR] at hy hy'
  rw [hfb] at hz hz'
  rw [box_writeLoc2 h0 hR hfb hsw hx hy hz] at h1
  rw [box_writeLoc2 h0 hR hfb hsw hx' hy' hz', ← h1] at h2
  have ha := congrArg Loc.addr (Option.some.inj h2)
  simp only [Nat.add_left_cancel_iff] at ha
  have := TensorCopy.box_offset_inj hx hz hx' hz' ha.symm
  omega

end

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.RoleWord -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX

variable {L : Launch} {g pc : Nat} {A : List Assumption} {t : TState} {e : Event}

/-- The 32-bit wrap of `x + n` as the address of a shared symbol plus an offset is its residue. -/
theorem wrapAddr32_ofNat (x n : Nat) :
    wrapAddr 32 (BitVec.ofNat 64 x) (n : Int) = (x + n) % 2 ^ 32 := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have h : ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = n % 2 ^ 64 := by
    omega
  rw [h]
  omega

/-- The footprint of a plain four-byte access at `l`, element `elem` of its vector access. -/
@[expose] def wordAcc (l : Loc) (elem : Nat := 0) : Acc := { loc := l, size := 4, elem := elem }

/-- `st.shared.v<vec>.b32 [global_smem + off], {srcs}`, as the decoder gives it. -/
@[expose] def symStore (vec : Nat) (off : Int) (srcs : List Opnd) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .b 32, vec := vec,
    addr := { base := .sharedSym 0, off := off }, srcs := srcs }

theorem symStore_rule {vec : Nat} {off : Int} {srcs : List Opnd} (hl : srcs.length = vec)
    (hv : vec = 1 ∨ vec = 2 ∨ vec = 4) : (symStore vec off srcs).rule = some .threadAccess := by
  unfold symStore
  rcases hv with rfl | rfl | rfl <;> simp [MemAccess.rule, memTypeOk, DType.width, hl]

theorem symStore_loc (vec : Nat) (off : Int) (srcs : List Opnd) :
    (symStore vec off srcs).locSpace? = none := rfl

/-- **A store to a shared symbol plus an offset** writes element `j` (the thread's sub-step) of its
vector access: four bytes `storeValue 32` of the element's source, at `sharedBase + off + 4 j`
(modulo `2 ^ 32`) of the thread's CTA. -/
theorem fires_st_sym {vec j : Nat} {off : Int} {srcs : List Opnd} {o : Opnd} {v : Value}
    {u : TState} {op : Op} (hop : op = .mem (symStore vec off srcs)) (hoff : 0 ≤ off)
    (hsub : t.sub = j) (ho : srcs[j]? = some o)
    (hv : readValue L g t 32 o = .ok v)
    (hl : srcs.length = vec) (hvec : vec = 1 ∨ vec = 2 ∨ vec = 4)
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) :
    ∃ v', storeValue 32 v = .ok v' ∧
      e = ⟨pc, .wr (wordAcc ⟨.shared, g / L.block, (L.sharedBase + off.toNat) % 2 ^ 32 + 4 * j⟩ j)
        v'.toBytes⟩ := by
  subst hop
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hoff
  simp only [Int.toNat_natCast]
  have hm : memTmpl A L g t (symStore vec (n : Int) srcs) =
      accessTmpl A L g t (symStore vec (n : Int) srcs) := by
    simp [memTmpl, symStore_rule hl hvec, symStore_loc]
  simp only [eventTmpl] at hf
  change Fires pc (memTmpl A L g t (symStore vec (n : Int) srcs)) e (some u) at hf
  rw [hm] at hf
  simp only [accessTmpl, symStore] at hf
  rw [accessAcc_of_weak rfl] at hf
  have hw : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) (n : Int) =
      (L.sharedBase + 0 + n) % 2 ^ 32 := wrapAddr32_ofNat (L.sharedBase + 0) n
  simp only [accessLoc, pure, Except.pure, bind, Except.bind, hsub, elemAcc, hw] at hf
  simp [DType.width, ho, hv, CacheHints.globalOnly] at hf
  have hv8 : vec ≠ 8 := by rcases hvec with rfl | rfl | rfl <;> decide
  simp only [hv8, ↓reduceIte] at hf
  by_cases hal : (L.sharedBase + n) % 4294967296 % (4 * vec) = 0
  · simp only [hal, ↓reduceIte] at hf
    rcases hsv : storeValue 32 v with f | v'
    · simp only [hsv, Fires] at hf
      exact absurd hf.2 (by simp)
    · simp only [hsv, Fires, Loc.at] at hf
      exact ⟨v', rfl, by rw [hf.1]; rfl⟩
  · simp only [hal, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd hf.2 (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof

private theorem scalar_sub {A L g t e u pc x off} (hf : Fires pc (eventTmpl A L g t
    (.mem (symStore 1 off [.imm x]))) e (some u)) : t.sub = 0 := by
  by_contra h
  have miss : ([Opnd.imm x] : List Opnd)[t.sub]? = none := List.getElem?_eq_none (by simp; omega)
  have hr : (symStore 1 off [.imm x]).rule = some .threadAccess :=
    symStore_rule rfl (Or.inl rfl)
  simp only [eventTmpl,memTmpl,hr] at hf
  change Fires pc (accessTmpl A L g t (symStore 1 off [.imm x])) e (some u) at hf
  simp only [accessTmpl,symStore,miss] at hf
  split at hf <;> cases hf.2

/-- The two scalar publications to the dispatch table write immediate words. -/
theorem role_word {Q L m X g k pc a bs x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨pc,.wr a bs⟩)
    (site : (pc=570 ∧ x=16777730) ∨ (pc=2848 ∧ x=50529027)) :
    a = wordAcc ⟨.shared,g/L.block,L.sharedBase+213336⟩ ∧ bs = (b32 x).toBytes := by
  have code : kernel.code[pc]? = some ⟨none,.mem (symStore 1 213336 [.imm x])⟩ := by
    rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (code_at% 570)
    · exact (code_at% 2848)
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  obtain rfl := Option.some.inj (hc.symm.trans code)
  cases o with
  | none =>
    rcases V5.fires_none_ends fire with ⟨_,bad⟩|bad <;> cases bad
  | some u =>
    change Fires pc (eventTmpl Assumptions.all L g t (.mem (symStore 1 213336 [.imm x])))
      ⟨pc,.wr a bs⟩ (some u) at fire
    generalize Assumptions.all = A at fire
    have sub := scalar_sub (off := 213336) (A := A) (L := L) (g := g) (t := t)
      (pc := pc) (x := (x : Int))
      (u := u) (e := ⟨pc,.wr a bs⟩)
    have src : readValue L g t 32 (.imm x) = .ok (b32 x) := by
      rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    have get := fires_st_sym (A := A) (L := L) (g := g) (pc := pc) (t := t)
      (e := ⟨pc,.wr a bs⟩) (u := u) (op := .mem (symStore 1 213336 [.imm x]))
      (vec := 1) (off := 213336) (srcs := [.imm x]) (j := 0) (o := .imm x) (v := b32 x)
      rfl (by decide)
    generalize eventTmpl A L g t (.mem (symStore 1 213336 [.imm x])) = tpl at fire get sub
    obtain ⟨v,hv,eq⟩ := get (sub (by exact fire)) rfl src rfl (Or.inl rfl) (by exact fire)
    rw [storeValue_of_bytes (by rfl)] at hv
    cases hv
    obtain ⟨addr,rfl⟩ := Kind.wr.inj (congrArg Event.kind eq)
    have bound := hp.sharedRange
    change L.sharedBase+213340≤2^18 at bound
    change a = wordAcc ⟨.shared,g/L.block,(L.sharedBase+213336)%2^32 + 4*0⟩ 0 at addr
    rw [Nat.mod_eq_of_lt (show L.sharedBase+213336<2^32 by omega)] at addr
    exact ⟨addr,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- A word of the block table of request `z` that a block-table load reads: the page of one of
its slabs. -/
@[expose] def PageWord (Q : Params) (z : Nat) (v : Value) : Prop :=
  ∃ s < 2 * Q.blocks z, v = b32 (Q.page z s)

/-- The block-table word the loop of counter `c` reads at CTA coordinate `x`: the page of slab
`2 (splits j + x) + δ` of request `z`, for the loop index `j` that `c` holds. -/
@[expose] def PageAt (Q : Params) (z x δ : Nat) (c v : Value) : Prop :=
  ∃ j, c = b32 j ∧ j < 2 ^ 31 ∧ 2 * (Q.splits * j + x) + δ < 2 * Q.blocks z ∧
    v = b32 (Q.page z (2 * (Q.splits * j + x) + δ))

theorem PageAt.word {Q : Params} {z x δ : Nat} {c v : Value} (h : PageAt Q z x δ c v) :
    PageWord Q z v :=
  let ⟨_, _, _, hs, e⟩ := h
  ⟨_, hs, e⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
end

public section

/-! Unique, published initialization of an mbarrier and its subsequent lifetime. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof AsyncCopy MBarrier

noncomputable section

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

variable (hX : Consistent L K A mem0 X) {m : Loc} {e : EvId} {c : Nat} (hinit : X.MbInit e m c)
    (hcount : validCount c) (hsite : ∀ i pc n, X.get i = some ⟨pc, .mbInit m n⟩ → i = e ∧ n = c)
include hX hinit hcount hsite

/-- **An object initialized once, published to its other records, is initialized first.** -/
theorem initFirst_of_published
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    PairTmaRing.InitFirst X m c := by
  intro _ _
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  refine ⟨r0, h0, ha, hf, fun q hq ⟨n, hqa⟩ => ?_⟩
  exact hX.record_eq hq (List.mem_of_getElem? h0)
    ((BarTable.init_source_of_site hX hsite hq hqa).1.trans hid.symm)

/-- **Every record of an object initialized once and published lies in an initialized lifetime
published to its issue**, in an execution with no invalidation. -/
theorem objectPublished_of_init (hinval : ∀ v m', ¬ X.MbInval v m')
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    ∀ r ∈ X.objects m, ObjectPublished L X m r := by
  intro r hr
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  exact objectPublished_of_first hX h0 hid ha hf hinit hinval hpub hr

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.KvBox -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

open TensorDescriptor
noncomputable section
variable {Q : Params} {L : Launch} {mem0 : Mem0}

theorem i32_of_lt {x : Nat} (h : x < 2 ^ 31) : i32 x = (x : Int) := by
  unfold i32
  rw [BitVec.toInt_ofNat', Int.bmod_def]
  have h1 : ((x : Int) % (2 ^ 32 : Nat)) = x := by
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  push_cast at h1 ⊢
  rw [h1]
  split_ifs with h2
  · rfl
  · exfalso; omega

theorem i32_mod (x : Nat) : i32 (x % 2 ^ 32) = i32 x := by
  unfold i32
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

theorem kvCopySpec_mod (Q : Params) (cta col row dst : Nat) (bar : Loc) :
    kvCopySpec Q cta (col % 2 ^ 32) (row % 2 ^ 32) dst bar = kvCopySpec Q cta col row dst bar := by
  unfold kvCopySpec
  rw [i32_mod, i32_mod]

/-- **A box inside the map has no out-of-bounds element.** -/
theorem kv_noOob (Q : Params) {col row : Nat} (hc : col + 64 ≤ Q.slotStride)
    (hr : row + 64 ≤ Q.rows) (hc2 : col < 2 ^ 31) (hr2 : row < 2 ^ 31) :
    ¬ TensorHasOob (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass) ![i32 col, i32 row] none := by
  rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, hn⟩
  apply hn
  intro axis
  simp [mapKv, TensorTile.count, TensorTile.step] at hx
  simp [mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step] at hy
  have hi : i32 col = col := i32_of_lt hc2
  have hj : i32 row = row := i32_of_lt hr2
  fin_cases axis
  · show 0 ≤ i32 col + ((x * 1 : Nat) : Int) ∧
      i32 col + ((x * 1 : Nat) : Int) < (Q.slotStride : Int)
    omega
  · show 0 ≤ i32 row + ((y * 1 : Nat) : Int) ∧ i32 row + ((y * 1 : Nat) : Int) < (Q.rows : Int)
    omega

/-- The slot of element `(x, y)`, byte `z` of a KV box. -/
@[expose]
def boxSlot (b sS rows : Nat) (cls : AllocationClass) {x y z : Nat} (hx : x < 64) (hy : y < 64)
    (hz : z < 2) : TensorTransfer.Slot (mapKv b sS rows cls) :=
  ⟨⟨x, by simpa [mapKv, TensorTile.count, TensorTile.step] using hx⟩,
    ⟨y, by simpa [mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step] using hy⟩,
    ⟨z, by simpa [mapKv, Format.bytes] using hz⟩⟩

/-- **A KV copy reads, at element `(x, y)` of its box inside the map, the cache element at the
box's origin plus `(x, y)`.** -/
theorem kv_readLoc (Q : Params) (cta col row dst : Nat) (bar : Loc) {x y z : Nat}
    (hno : ¬ TensorHasOob (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass)
        ![i32 col, i32 row] none)
    (hx : x < 64) (hy : y < 64) (hz : z < 2) :
    ∃ r c : Nat, (r : Int) = i32 row + y ∧ (c : Int) = i32 col + x ∧
      TensorCopy.readLoc (kvCopySpec Q cta col row dst bar) x y z =
        some ⟨.global, 0, Q.kvBase + 2 * (Q.slotStride * r + c) + z⟩ := by
  have hslot : TensorTransfer.slotAt (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass) x y z =
      some (boxSlot Q.kvBase Q.slotStride Q.rows Q.kvClass hx hy hz) := by
    simp [TensorTransfer.slotAt, boxSlot, mapKv, TensorTile.count,
      TensorTile.step, TensorTile.rows, TensorTile.rowsOf, Format.bytes, hx, hy, hz]
  have hin := not_exists.mp hno (boxSlot Q.kvBase Q.slotStride Q.rows Q.kvClass hx hy hz)
  rw [not_not] at hin
  have h0 := hin 0
  have h1 := hin (Fin.succ 0)
  simp only [TensorTransfer.coord, TensorTransfer.index, TensorTile.coord, TensorTile.indexOf,
    geometry, mapKv, boxSlot, Fin.cases_succ, Fin.cases_zero] at h0 h1
  simp [TensorTile.step, TensorTile.unflatten] at h0 h1
  refine ⟨(i32 row + y).toNat, (i32 col + x).toNat, by omega, by omega, ?_⟩
  have hga : (kvCopySpec Q cta col row dst bar).globalAddress
      (boxSlot Q.kvBase Q.slotStride Q.rows Q.kvClass hx hy hz) =
      some (Q.kvBase + 2 * (Q.slotStride * (i32 row + y).toNat + (i32 col + x).toNat) + z) := by
    change TensorAddress.lookup (geometry (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass))
      (TensorTransfer.coord (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass) ![i32 col, i32 row]
        none (boxSlot Q.kvBase Q.slotStride Q.rows Q.kvClass hx hy hz)) z = _
    rw [TensorAddress.lookup_some_iff]
    refine ⟨hin, by simpa [mapKv, geometry, Format.bytes] using hz, ?_⟩
    simp only [TensorAddress.byteAddress, Fin.sum_univ_succ, Fin.sum_univ_zero, geometry,
      mapKv, TensorTransfer.coord, TensorTransfer.index,
      TensorTile.coord, TensorTile.indexOf, boxSlot, Fin.cases_succ, Fin.cases_zero, Format.bytes]
    simp [TensorTile.step, TensorTile.unflatten]
    ring
  rw [TensorCopy.readLoc_source]
  refine Option.bind_eq_some_iff.mpr ⟨boxSlot Q.kvBase Q.slotStride Q.rows Q.kvClass hx hy hz,
    hslot, ?_⟩
  unfold TensorCopy.source
  erw [hga]
/-- **A box of a block that exists is inside the map.** -/
theorem kvbox_noOob (hpre : Pre Q L mem0) {r s kvh isV hh : Nat} (hr : r < Q.b)
    (hs : s < 2 * Q.blocks r) (hkvh : kvh < 2) (hV : isV ≤ 1) (hH : hh ≤ 1) (cta dst : Nat)
    (bar : Loc) :
    ¬ TensorHasOob
      (kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
        (Q.page r s * Q.pageRows + kvh * Q.headRows) dst bar).descriptor
      (kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
        (Q.page r s * Q.pageRows + kvh * Q.headRows) dst bar).origin
      (kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
        (Q.page r s * Q.pageRows + kvh * Q.headRows) dst bar).rows := by
  have hkc := hpre.kvCols kvh (by unfold kvHeads; omega)
  have hsl := hpre.slotStrideRange
  have hrr := hpre.rowsRange
  have hslab := hpre.slabInside r hr s hs kvh (by unfold kvHeads; omega)
  unfold headDim at hkc
  exact kv_noOob Q (col := kvh * Q.headCols + 128 * isV + 64 * hh)
    (row := Q.page r s * Q.pageRows + kvh * Q.headRows) (by omega) (by omega) (by omega)
    (by omega)

/-- A byte a KV copy reads is of a slot of its `(64, 64)` box of two-byte elements. -/
theorem kvCopy_readLoc_slot {cta col row dst : Nat} {bar : Loc} {x y z : Nat} {l : Loc}
    (h : TensorCopy.readLoc (kvCopySpec Q cta col row dst bar) x y z = some l) :
    x < 64 ∧ y < 64 ∧ z < 2 := by
  unfold TensorCopy.readLoc TensorTransfer.sourceLoc at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨slot, hslot, -⟩ := h
  unfold TensorTransfer.slotAt at hslot
  split_ifs at hslot with h1 h2 h3
  simp only [kvCopySpec, mapKv, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes] at h1 h2 h3
  simp at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- **A source byte of a K or V copy of a slab of a block that exists is the byte of the cache
at the box's origin plus the element.** -/
theorem kvCopy_readLoc_eq (hpre : Pre Q L mem0) {r sl kvh isV hh cta dst : Nat} {bar : Loc}
    (hr : r < Q.b) (hs : sl < 2 * Q.blocks r) (hkvh : kvh < kvHeads) (hV : isV ≤ 1)
    (hH : hh ≤ 1) {x y z : Nat} {l : Loc}
    (h : TensorCopy.readLoc (kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar) x y z = some l) :
    x < 64 ∧ y < 64 ∧ z < 2 ∧ l = ⟨.global, 0, Q.kvBase + 2 * (Q.slotStride *
      (Q.page r sl * Q.pageRows + kvh * Q.headRows + y) +
      (kvh * Q.headCols + 128 * isV + 64 * hh + x)) + z⟩ := by
  obtain ⟨hx, hy, hz⟩ := kvCopy_readLoc_slot h
  have hkc := hpre.kvCols kvh hkvh
  have hsl := hpre.slotStrideRange
  have hrr := hpre.rowsRange
  have hslab := hpre.slabInside r hr sl hs kvh hkvh
  unfold headDim at hkc
  have hno := kv_noOob Q (col := kvh * Q.headCols + 128 * isV + 64 * hh)
    (row := Q.page r sl * Q.pageRows + kvh * Q.headRows) (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨rr, cc, hrr', hcc', hl⟩ := kv_readLoc Q cta _ _ dst bar (x := x) (y := y)
    (z := z) hno hx hy hz
  rw [h] at hl
  cases hl
  rw [i32_of_lt (by omega)] at hrr' hcc'
  have hr2 : rr = Q.page r sl * Q.pageRows + kvh * Q.headRows + y := by omega
  have hc2 : cc = kvh * Q.headCols + 128 * isV + 64 * hh + x := by omega
  subst hr2 hc2
  exact ⟨hx, hy, hz, rfl⟩

/-- **A source byte of a K or V copy of a slab of a block that exists is an input byte.** -/
theorem kvCopy_readLoc_input (hpre : Pre Q L mem0) {r sl kvh isV hh cta dst : Nat} {bar : Loc}
    (hr : r < Q.b) (hs : sl < 2 * Q.blocks r) (hkvh : kvh < kvHeads) (hV : isV ≤ 1)
    (hH : hh ≤ 1) {x y z : Nat} {l : Loc}
    (h : TensorCopy.readLoc (kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar) x y z = some l) :
    l.space = .global ∧ l.cta = 0 ∧ Q.reads l.addr := by
  obtain ⟨hx, hy, hz, rfl⟩ := kvCopy_readLoc_eq hpre hr hs hkvh hV hH h
  refine ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨r, hr, sl, hs, kvh, hkvh, y, hy,
    128 * isV + 64 * hh + x, by unfold headDim; omega, z, hz, ?_⟩))⟩
  ring

end

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.MmaFoot -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

abbrev descHi : Nat := 1073758272
abbrev qkIdesc : Nat := 69207184
abbrev pvIdesc : Nat := 69272720

/-- The decoded QK instruction descriptor: `kind::f16` bf16 into f32, `64 × 128 × 16`,
`cta_group::1`, both operands K-major. -/
@[expose] def qkDesc : TcMma.Descriptor :=
  ⟨.one, .f16 .bf16 .f32, 64, 128, false, false, false, false, false⟩

/-- The decoded PV instruction descriptor: the B operand transposed (MN-major). -/
@[expose] def pvDesc : TcMma.Descriptor :=
  ⟨.one, .f16 .bf16 .f32, 64, 128, false, false, false, true, false⟩

theorem qkDesc_eq {d : TcMma.Descriptor} (h : TcMma.decode .one false .f16 qkIdesc = some d) :
    d = qkDesc := by
  have : TcMma.decode .one false .f16 qkIdesc = some qkDesc := by decide
  rw [this] at h
  exact (Option.some.inj h).symm

theorem pvDesc_eq {d : TcMma.Descriptor} (h : TcMma.decode .one false .f16 pvIdesc = some d) :
    d = pvDesc := by
  have : TcMma.decode .one false .f16 pvIdesc = some pvDesc := by decide
  rw [this] at h
  exact (Option.some.inj h).symm

theorem qkDesc_valid : TcMma.Valid qkDesc := by decide

theorem pvDesc_valid : TcMma.Valid pvDesc := by decide

/-- **The row of a K-major, 128-byte-swizzled address.** The swizzle keeps the 128-byte row of the
unswizzled address `start + 128 (r % 8) + stride (r / 8) + 2 k + byte`. -/
theorem byteAddress_k {start leading stride row k byte a : Nat}
    (h : TcShared.byteAddress 2 .k ⟨start, leading, stride, 0, false, false, .b128⟩ row k byte =
      some a) :
    a / 128 = (start + 128 * (row % 8) + stride * (row / 8) + 2 * k + byte) / 128 := by
  unfold TcShared.byteAddress at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [TcShared.Swizzle.offset]
    rw [TensorSwizzle.offset_row]
    simp only [TcShared.linear, TcShared.Swizzle.sectors, reduceCtorEq, ↓reduceIte]
    congr 1
    omega
  · cases h

/-- **A QK MMA's B operand reads only the half `[B, B + 16384)` of the K tile its start lies
in.** -/
theorem qk_b_foot {s : TcMma.OperandSpec} (hD : s.descriptor = qkDesc) {B c : Nat}
    (hB : B % 128 = 0) (hc : c ≤ 96) (hs : s.b = ⟨B + c, 0, 1024, 0, false, false, .b128⟩)
    {idx : Nat} {l : Loc} (h : s.byteLoc .b idx = some l) :
    l.space = .shared ∧ l.cta = s.lowCta ∧ B ≤ l.addr ∧ l.addr < B + 16384 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := qkDesc_valid
  simp only [qkDesc] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  cases hba : TcShared.byteAddress 2 TcShared.Major.k
      ⟨B + c, 0, 1024, 0, false, false, TcShared.Swizzle.b128⟩ (idx / 32 % 128) (idx / 2 % 16)
      (idx % 2) with
  | none => rw [hba] at h; cases h
  | some a =>
    rw [hba] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    have h1 := byteAddress_k hba
    refine ⟨rfl, by simp [hrow], ?_, ?_⟩ <;> simp only <;> omega

/-- **The row of an MN-major, 128-byte-swizzled address.** -/
theorem byteAddress_mn {start leading stride row k byte a : Nat}
    (h : TcShared.byteAddress 2 .mn ⟨start, leading, stride, 0, false, false, .b128⟩ row k byte =
      some a) :
    a / 128 = (start + 2 * (row % 8) + 16 * (row / 8 % 8) + leading * (row / 64) +
      128 * (k % 8) + stride * (k / 8) + byte) / 128 := by
  unfold TcShared.byteAddress at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [TcShared.Swizzle.offset]
    rw [TensorSwizzle.offset_row]
    simp only [TcShared.linear, TcShared.Swizzle.sectors, reduceCtorEq, ↓reduceIte, Nat.reduceDiv,
      Nat.reduceMul]
    congr 1
    omega
  · cases h

/-- **A PV MMA's B operand reads only the 32768 bytes `[B, B + 32768)` of the V tile**, the MMA
`j` of the block starting `2048 j` bytes in. -/
theorem pv_b_foot {s : TcMma.OperandSpec} (hD : s.descriptor = pvDesc) {B j : Nat}
    (hB : B % 128 = 0) (hj : j < 8)
    (hs : s.b = ⟨B + 2048 * j, 16384, 1024, 0, false, false, .b128⟩)
    {idx : Nat} {l : Loc} (h : s.byteLoc .b idx = some l) :
    l.space = .shared ∧ l.cta = s.lowCta ∧ B ≤ l.addr ∧ l.addr < B + 32768 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, pvDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := pvDesc_valid
  simp only [pvDesc] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  cases hba : TcShared.byteAddress 2 TcShared.Major.mn
      ⟨B + 2048 * j, 16384, 1024, 0, false, false, TcShared.Swizzle.b128⟩ (idx / 32 % 128)
      (idx / 2 % 16) (idx % 2) with
  | none => rw [hba] at h; cases h
  | some a =>
    rw [hba] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    have h1 := byteAddress_mn hba
    refine ⟨rfl, by simp [hrow], ?_, ?_⟩ <;> simp only <;> omega

/-! ### The descriptors the MMA warp builds -/

/-- The shared-memory descriptor that the word `lo + 0x40004040 · 2^32` decodes to. -/
@[expose] def sdesc (lo : Nat) : TcShared.Descriptor :=
  ⟨lo % 32768 * 16, lo / 65536 % 32768 * 16, 1024, 0, false, false, .b128⟩

/-- A word whose swizzle, reserved and version fields are those of the 128-byte swizzle decodes
to its fields. -/
theorem decode_b128 {x : Nat} (hs : x / 2 ^ 61 % 8 = 2)
    (hc : x < 2 ^ 64 ∧ x / 2 ^ 15 % 2 = 0 ∧ x / 2 ^ 31 % 2 = 0 ∧ x / 2 ^ 46 % 8 = 1 ∧
      x / 2 ^ 54 % 128 = 0) :
    TcShared.decode x = some ⟨x % 2 ^ 15 * 16, x / 2 ^ 16 % 2 ^ 15 * 16, x / 2 ^ 32 % 2 ^ 14 * 16,
      x / 2 ^ 49 % 8, x / 2 ^ 52 % 2 = 1, x / 2 ^ 53 % 2 = 1, .b128⟩ := by
  unfold TcShared.decode
  rw [hs]
  simp only [TcShared.decodeSwizzle, hc, and_self, ↓reduceIte]

/-- A descriptor `lo + hi · 2^32` with the high word's fields of `0x40004040`. -/
theorem sdesc_decode_of {lo hi : Nat} (hlo : lo < 2 ^ 31) (h15 : lo / 2 ^ 15 % 2 = 0)
    (hhi : hi < 2 ^ 32) (h61 : hi / 2 ^ 29 % 8 = 2) (h46 : hi / 2 ^ 14 % 8 = 1)
    (h54 : hi / 2 ^ 22 % 128 = 0) (h49 : hi / 2 ^ 17 % 8 = 0) (h52 : hi / 2 ^ 20 % 2 = 0)
    (h53 : hi / 2 ^ 21 % 2 = 0) (h32 : hi % 2 ^ 14 = 64) :
    TcShared.decode (lo + hi * 2 ^ 32) = some (sdesc lo) := by
  rw [decode_b128 (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩]
  have e1 : (lo + hi * 2 ^ 32) % 2 ^ 15 * 16 = lo % 32768 * 16 := by omega
  have e2 : (lo + hi * 2 ^ 32) / 2 ^ 16 % 2 ^ 15 * 16 = lo / 65536 % 32768 * 16 := by omega
  have e3 : (lo + hi * 2 ^ 32) / 2 ^ 32 % 2 ^ 14 * 16 = 1024 := by omega
  have e4 : (lo + hi * 2 ^ 32) / 2 ^ 49 % 8 = 0 := by omega
  have e5 : ¬ (lo + hi * 2 ^ 32) / 2 ^ 52 % 2 = 1 := by omega
  have e6 : ¬ (lo + hi * 2 ^ 32) / 2 ^ 53 % 2 = 1 := by omega
  simp only [e1, e2, e3, e4, e5, e6, decide_false, sdesc]

theorem sdesc_decode {lo : Nat} (hlo : lo < 2 ^ 31) (h15 : lo / 2 ^ 15 % 2 = 0) :
    TcShared.decode (lo + descHi * 2 ^ 32) = some (sdesc lo) :=
  sdesc_decode_of hlo h15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The K-major descriptor of a low word below `2 ^ 15`: start `lo * 16`, stride 1024, 128-byte
swizzle. -/
theorem decode_k {lo : Nat} (h : lo < 2 ^ 15) :
    TcShared.decode (lo + descHi * 2 ^ 32) =
      some ⟨lo * 16, 0, 1024, 0, false, false, .b128⟩ := by
  rw [sdesc_decode (by omega) (by omega)]
  have h1 : lo % 32768 * 16 = lo * 16 := by omega
  have h2 : lo / 65536 % 32768 * 16 = 0 := by omega
  simp only [sdesc, h1, h2]

/-- The V operand's descriptor, bit 26 of the low word set: leading offset 16384. -/
theorem decode_v {lo : Nat} (h : lo < 2 ^ 15) :
    TcShared.decode (lo + 2 ^ 26 + descHi * 2 ^ 32) =
      some ⟨lo * 16, 16384, 1024, 0, false, false, .b128⟩ := by
  rw [sdesc_decode (lo := lo + 2 ^ 26) (by omega) (by omega)]
  have h1 : (lo + 2 ^ 26) % 32768 * 16 = lo * 16 := by omega
  have h2 : (lo + 2 ^ 26) / 65536 % 32768 * 16 = 16384 := by omega
  simp only [sdesc, h1, h2]

/-- **A QK MMA's A operand (the Q tile) reads only `[B, B + 8192)`**: 64 rows of 128 bytes in the
128-byte-swizzled, K-major layout. -/
theorem qk_a_foot {s : TcMma.OperandSpec} (hD : s.descriptor = qkDesc) {B c : Nat}
    (hB : B % 128 = 0) (hc : c ≤ 96) (hs : s.a = ⟨B + c, 0, 1024, 0, false, false, .b128⟩)
    (haT : s.aTmem = none) {idx : Nat} {l : Loc} (h : s.byteLoc .a idx = some l) :
    l.space = .shared ∧ l.cta = s.lowCta ∧ B ≤ l.addr ∧ l.addr < B + 8192 := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs, haT,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := qkDesc_valid
  simp only [qkDesc] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  cases hba : TcShared.byteAddress 2 TcShared.Major.k
      ⟨B + c, 0, 1024, 0, false, false, TcShared.Swizzle.b128⟩ (idx / 32 % 64) (idx / 2 % 16)
      (idx % 2) with
  | none => rw [hba] at h; cases h
  | some a =>
    rw [hba] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    have h1 := byteAddress_k hba
    refine ⟨rfl, by simp [hrow], ?_, ?_⟩ <;> simp only <;> omega

/-- **A PV MMA reads no byte of A from shared memory**: A is in Tensor Memory. -/
theorem pv_a_none {s : TcMma.OperandSpec} {a : Nat} (haT : s.aTmem = some a) {idx : Nat} :
    s.byteLoc .a idx = none := by
  unfold TcMma.OperandSpec.byteLoc
  simp [haT]

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.BarOne -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5.Core (get_source)

/-- All whole-CTA synchronizations on the publication barrier. -/
@[expose] def barOneSites : List Nat :=
  [573,575,2334,2335,2338,2346,2419,2424,2554,2557,2558,2846,2849]

private def sync (op : Op) (id : Nat) : Bool :=
  match op with
  | .barSync (.imm v) _ => v == (id : Int)
  | _ => false

private theorem sync_op {op id} (h : sync op id = true) :
    ∃ a, op = .barSync (.imm id) a := by
  unfold sync at h
  split at h <;> simp_all

private def halfSync : Op → Bool
  | .barSyncN (.imm 0) (.imm 128) _ => true
  | _ => false

private theorem half_op {op} (h : halfSync op = true) :
    ∃ a, op = .barSyncN (.imm 0) (.imm 128) a := by
  unfold halfSync at h
  split at h <;> simp_all

private def matchesSite (x : Instr × Nat) : Bool :=
  if x.2 ∈ barOneSites then x.1.guard.isNone && sync x.1.op 1
  else !barOp x.1.op || sync x.1.op 0 || halfSync x.1.op

private theorem checked : kernel.code.zipIdx.all matchesSite = true := by decide +kernel

private theorem sync_kind {A L g t pc e o id al} (hid : id < 16)
    (hf : Fires pc (eventTmpl A L g t (.barSync (.imm (id : Nat)) al)) e o) :
    e = ⟨pc, .bar id none .sync⟩ := by
  have himm : readBits L g t 32 (Opnd.imm (id : Int)) = .ok (BitVec.ofNat 64 id) := by
    simp only [readBits, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    omega
  simp only [eventTmpl, barTmpl, himm, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), show ¬ 16 ≤ id by omega, ↓reduceIte] at hf
  exact hf.1

/-- At a firing instruction the barrier-1 prefix counter advances precisely at
the listed pcs. A half-CTA synchronization records count 128 on barrier 0. -/
theorem barOne_fires {A L g t pc e o ins} (hb : L.block = 256)
    (hc : kernel.code[pc]? = some ins) (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    Execution.isBarId 1 e = decide (pc ∈ barOneSites) := by
  have h := List.all_eq_true.mp checked (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  by_cases hpc : pc ∈ barOneSites
  · simp only [matchesSite,hpc,↓reduceIte,Bool.and_eq_true] at h
    obtain ⟨_,hop⟩ := sync_op h.2
    rw [hop] at hf
    rw [sync_kind (by decide) hf]
    simp [Execution.isBarId,hpc]
  · simp only [matchesSite,hpc,↓reduceIte,Bool.or_eq_true,Bool.not_eq_true'] at h
    simp only [hpc,decide_false]
    cases he : Execution.isBarId 1 e with
    | false => rfl
    | true =>
      obtain ⟨ep,k⟩ := e
      cases k <;> simp [Execution.isBarId] at he
      subst he
      have hbar := fires_bar_op hf rfl
      rcases h with (bad | whole) | half
      · simp [bad] at hbar
      · obtain ⟨_,hop⟩ := sync_op whole
        rw [hop] at hf
        cases sync_kind (by decide) hf
      · obtain ⟨_,hop⟩ := half_op half
        rw [hop] at hf
        cases fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide) (by decide)
          (by decide) (by omega) hf

/-- The publication barrier always synchronizes the full CTA and records no count. -/
theorem publication_kind {L m X i pc cnt mode} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block=256) (he : X.get i = some ⟨pc,.bar 1 cnt mode⟩) :
    cnt = none ∧ mode = .sync := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,code,fire⟩ := get_source hX he
  · cases bad
  have hit := barOne_fires hb code fire
  change true = decide (pc ∈ barOneSites) at hit
  have site := of_decide_eq_true hit.symm
  have check := List.all_eq_true.mp checked (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr code)
  simp only [matchesSite,site,↓reduceIte,Bool.and_eq_true] at check
  obtain ⟨_,op⟩ := sync_op check.2
  rw [op] at fire
  cases sync_kind (by decide) fire
  exact ⟨rfl,rfl⟩

private def zeroCheck (x : Instr × Nat) : Bool :=
  (!sync x.1.op 0 || x.2 ∈ BarRow.fullZeroSites) &&
  (!halfSync x.1.op || x.2 ∈ BarRow.halfZeroSites)

private theorem zeroSites : kernel.code.zipIdx.all zeroCheck = true := by decide +kernel

/-- Classification of every recorded CTA-barrier event, including the two final
full-CTA rendezvous. The half-CTA instructions record a count of 128. -/
theorem recorded_bar {L m X i pc id cnt mode} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block=256) (he : X.get i = some ⟨pc,.bar id cnt mode⟩) :
    mode=.sync ∧ ((id=1 ∧ cnt=none ∧ pc ∈ barOneSites) ∨
      (id=0 ∧ cnt=none ∧ pc ∈ BarRow.fullZeroSites) ∨
      (id=0 ∧ cnt=BarRow.recCnt L.block 128 ∧ pc ∈ BarRow.halfZeroSites)) := by
  obtain ⟨_,bad⟩ | ⟨_,ins,_,_,code,fire⟩ := get_source hX he
  · cases bad
  have isBar := fires_bar_op fire rfl
  have atPC : (ins,pc) ∈ kernel.code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr code
  have check := List.all_eq_true.mp checked (ins,pc) atPC
  have loc := List.all_eq_true.mp zeroSites (ins,pc) atPC
  simp only [zeroCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at loc
  by_cases one : pc ∈ barOneSites
  · simp only [matchesSite,one,↓reduceIte,Bool.and_eq_true] at check
    obtain ⟨_,op⟩ := sync_op check.2
    rw [op] at fire
    cases sync_kind (by decide) fire
    exact ⟨rfl,.inl ⟨rfl,rfl,one⟩⟩
  · simp only [matchesSite,one,↓reduceIte,isBar,Bool.not_true,Bool.false_or,
      Bool.or_eq_true] at check
    rcases check with full|half
    · have site := loc.1.resolve_left (by simp [full])
      obtain ⟨_,op⟩ := sync_op full
      rw [op] at fire
      cases sync_kind (by decide) fire
      exact ⟨rfl,.inr (.inl ⟨rfl,rfl,site⟩)⟩
    · have site := loc.2.resolve_left (by simp [half])
      obtain ⟨_,op⟩ := half_op half
      rw [op] at fire
      cases fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide) (by decide)
        (by decide) (by omega) fire
      exact ⟨rfl,.inr (.inr ⟨rfl,by rw [hb]; decide,site⟩)⟩

theorem final_kind {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i=some e) (site : finalSync e.pc=true) (hu : ∀ f, e.kind≠.ub f) :
    e.kind=.bar 0 none .sync := by
  have fetch : kernel.code[e.pc]? = some ⟨none,.barSync (.imm 0) true⟩ := by
    simp only [finalSync,Bool.or_eq_true,beq_iff_eq] at site
    rcases site with eq|eq <;> rw [eq]
    · exact (code_at% 2850)
    · exact (code_at% 2853)
  obtain ⟨f,bad⟩|⟨_,_,_,_,code,fire⟩ := get_source hX he
  · exact (hu f bad).elim
  cases Option.some.inj (code.symm.trans fetch)
  exact congrArg Event.kind (sync_kind (id := 0) (by decide) fire)

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.KvCover -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

theorem k_byteLoc {sp : TcMma.OperandSpec} (hD : sp.descriptor = qkDesc) {st : Nat}
    (hs : sp.b = ⟨st, 0, 1024, 0, false, false, .b128⟩) {r k z : Nat} (hr : r < 128)
    (hk : k < 16) (hz : z < 2) :
    sp.byteLoc .b (32 * r + 2 * k + z) =
      some ⟨.shared, sp.lowCta, TensorSwizzle.offset .b128 0 (st + 128 * r + 2 * k + z)⟩ := by
  have hdiv : (32 * r + 2 * k + z) / (16 * 2) = r := by omega
  have hkdiv : (32 * r + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * r + 2 * k + z) % 2 = z := by omega
  have hlocal : r % (128 / 1) = r := by omega
  have hv := qkDesc_valid
  have hadr : TcShared.byteAddress 2 .k ⟨st, 0, 1024, 0, false, false, .b128⟩ r k z =
      some (TensorSwizzle.offset .b128 0 (st + 128 * r + 2 * k + z)) := by
    simp only [TcShared.byteAddress, TcShared.Swizzle.offset]
    rw [TcShared.linear_k128 2 _ r k rfl]
    simp only [hz, reduceCtorEq, ne_eq, not_false_eq_true, imp_self, and_self,
      ↓reduceIte, Option.some.injEq, IsEmpty.forall_iff]
    congr 1
    omega
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkDesc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent, CtaGroup.size,
    hdiv, TcMma.Operand.major, hlocal, hkdiv, hbmod, hs] at hv ⊢
  simp [hv, hr, hadr]

/-- **The byte of a PV step's B operand**: row `n`, contraction `k < 16`, byte `z` of the
MN-major, 128-byte-swizzled operand at start `st` with leading offset 16384. -/
theorem v_byteLoc {sp : TcMma.OperandSpec} (hD : sp.descriptor = pvDesc) {st : Nat}
    (hs : sp.b = ⟨st, 16384, 1024, 0, false, false, .b128⟩) {n k z : Nat} (hn : n < 128)
    (hk : k < 16) (hz : z < 2) :
    sp.byteLoc .b (32 * n + 2 * k + z) =
      some ⟨.shared, sp.lowCta, TensorSwizzle.offset .b128 0
        (st + 16384 * (n / 64) + 2 * (n % 64) + 128 * k + z)⟩ := by
  have hdiv : (32 * n + 2 * k + z) / (16 * 2) = n := by omega
  have hkdiv : (32 * n + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * n + 2 * k + z) % 2 = z := by omega
  have hlocal : n % (128 / 1) = n := by omega
  have hv := pvDesc_valid
  have hadr : TcShared.byteAddress 2 .mn ⟨st, 16384, 1024, 0, false, false, .b128⟩ n k z =
      some (TensorSwizzle.offset .b128 0 (st + 16384 * (n / 64) + 2 * (n % 64) + 128 * k + z)) := by
    simp only [TcShared.byteAddress, TcShared.Swizzle.offset, TcShared.linear,
      TcShared.Swizzle.sectors, reduceCtorEq, ↓reduceIte, Nat.reduceDiv, Nat.reduceMul]
    split
    · congr 2
      omega
    · rename_i hc
      exact absurd (by simp [hz]) hc
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvDesc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent, CtaGroup.size,
    hdiv, TcMma.Operand.major, hlocal, hkdiv, hbmod, hs] at hv ⊢
  simp [hv, hn, hadr]

/-- **A byte of a K region** `[B, B + 32768)` is the B operand byte of a QK step `j`, whose
operand starts at `B + 16384 (j / 4) + 32 (j % 4)`. -/
theorem k_cover {B a : Nat} (hB : B % 128 = 0) (ha : a < 32768) :
    ∃ j : Fin 8, ∃ idx, ∀ sp : TcMma.OperandSpec, sp.descriptor = qkDesc →
      sp.b = ⟨B + 16384 * (j / 4) + 32 * (j % 4), 0, 1024, 0, false, false, .b128⟩ →
      sp.byteLoc .b idx = some ⟨.shared, sp.lowCta, B + a⟩ := by
  have hrow := TensorSwizzle.offset_row .b128 0 (B + a)
  have hinv := TensorSwizzle.offset_involutive .b128 0 (B + a)
  generalize TensorSwizzle.offset .b128 0 (B + a) = A' at hrow hinv
  refine ⟨⟨4 * ((A' - B) / 16384) + (A' - B) % 128 / 32, by omega⟩,
    32 * ((A' - B) % 16384 / 128) + 2 * ((A' - B) % 32 / 2) + (A' - B) % 2,
    fun sp hD hs => ?_⟩
  rw [k_byteLoc hD hs (by omega) (by omega) (by omega)]
  have he : B + 16384 * ((4 * ((A' - B) / 16384) + (A' - B) % 128 / 32) / 4) +
      32 * ((4 * ((A' - B) / 16384) + (A' - B) % 128 / 32) % 4) +
      128 * ((A' - B) % 16384 / 128) + 2 * ((A' - B) % 32 / 2) + (A' - B) % 2 = A' := by
    omega
  simp only [he, hinv]

/-- **A byte of a V region** `[B, B + 32768)` is the B operand byte of a PV step `j`, whose
operand starts at `B + 2048 j`. -/
theorem v_cover {B a : Nat} (hB : B % 128 = 0) (ha : a < 32768) :
    ∃ j : Fin 8, ∃ idx, ∀ sp : TcMma.OperandSpec, sp.descriptor = pvDesc →
      sp.b = ⟨B + 2048 * j, 16384, 1024, 0, false, false, .b128⟩ →
      sp.byteLoc .b idx = some ⟨.shared, sp.lowCta, B + a⟩ := by
  have hrow := TensorSwizzle.offset_row .b128 0 (B + a)
  have hinv := TensorSwizzle.offset_involutive .b128 0 (B + a)
  generalize TensorSwizzle.offset .b128 0 (B + a) = A' at hrow hinv
  refine ⟨⟨(A' - B) % 16384 / 2048, by omega⟩,
    32 * (64 * ((A' - B) / 16384) + (A' - B) % 128 / 2) + 2 * ((A' - B) % 2048 / 128) +
      (A' - B) % 2, fun sp hD hs => ?_⟩
  rw [v_byteLoc hD hs (by omega) (by omega) (by omega)]
  have he : B + 2048 * ((A' - B) % 16384 / 2048) +
      16384 * ((64 * ((A' - B) / 16384) + (A' - B) % 128 / 2) / 64) +
      2 * ((64 * ((A' - B) / 16384) + (A' - B) % 128 / 2) % 64) +
      128 * ((A' - B) % 2048 / 128) + (A' - B) % 2 = A' := by
    omega
  simp only [he, hinv]


/-- An MMA's operand byte at a location covers it. -/
theorem covers_of_byteLoc {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {isB : Bool} {idx : Nat} {l : Loc} (hi : X.MmaIssue i d s acc mask)
    (hl : s.byteLoc (if isB then .b else .a) idx = some l) :
    AsyncCovers X i (.mmaRead isB idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, .inl ⟨d, s, acc, mask, hi, hl⟩⟩,
    ⟨rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.MmaIssue -/

section

public section

/-! # The MMAs' issue checks

Pure geometry: a QK MMA (descriptor `qkDesc`, both operands K-major in shared memory, D at column
`128 (i % 2)`) and a PV MMA (descriptor `pvDesc`, A in Tensor Memory at `128 b + 8 j`, B MN-major,
D at column 256) pass `TcMma.IssueShape`: the shared descriptors are encoded and every operand byte
has an address. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

private theorem addr_k {st row k byte : Nat} (h : byte < 2) :
    ∃ a, TcShared.byteAddress 2 .k ⟨st, 0, 1024, 0, false, false, .b128⟩ row k byte = some a := by
  unfold TcShared.byteAddress
  simp [h]

private theorem addr_mn {st row k byte : Nat} (h : byte < 2) :
    ∃ a, TcShared.byteAddress 2 .mn ⟨st, 16384, 1024, 0, false, false, .b128⟩ row k byte =
      some a := by
  unfold TcShared.byteAddress
  simp [h]

/-- Every byte of a QK MMA's shared operand has an address. -/
theorem qk_byteLoc {s : TcMma.OperandSpec} {op : TcMma.Operand} {st : Nat}
    (hD : s.descriptor = qkDesc) (haT : op = .a → s.aTmem = none)
    (hs : (match op with | .a => s.a | .b => s.b) = ⟨st, 0, 1024, 0, false, false, .b128⟩)
    {idx : Nat} (hi : idx < TcMma.Operand.bytes op s.descriptor) :
    ∃ loc, s.byteLoc op idx = some loc := by
  have hv := qkDesc_valid
  simp only [qkDesc] at hv
  unfold TcMma.OperandSpec.byteLoc
  cases op
  · simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
      TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi hs haT ⊢
    simp [hv, haT, hs] at hi ⊢
    obtain ⟨a, ha⟩ := addr_k (st := st) (row := idx / 32 % 64) (k := idx / 2 % 16)
      (byte := idx % 2) (by omega)
    rw [ha]
    exact ⟨by omega, _, rfl⟩
  · simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
      TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi hs ⊢
    simp [hv, hs] at hi ⊢
    obtain ⟨a, ha⟩ := addr_k (st := st) (row := idx / 32 % 128) (k := idx / 2 % 16)
      (byte := idx % 2) (by omega)
    rw [ha]
    exact ⟨by omega, _, rfl⟩

/-- Every B byte of a PV MMA has an address. -/
theorem pv_bLoc {s : TcMma.OperandSpec} {st : Nat} (hD : s.descriptor = pvDesc)
    (hs : s.b = ⟨st, 16384, 1024, 0, false, false, .b128⟩) {idx : Nat}
    (hi : idx < TcMma.Operand.bytes .b s.descriptor) : ∃ loc, s.byteLoc .b idx = some loc := by
  have hv := pvDesc_valid
  simp only [pvDesc] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
    TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes, TcMma.Operand.rows] at hi hs ⊢
  simp [hv, hs] at hi ⊢
  obtain ⟨a, ha⟩ := addr_mn (st := st) (row := idx / 32 % 128) (k := idx / 2 % 16)
    (byte := idx % 2) (by omega)
  rw [ha]
  exact ⟨by omega, _, rfl⟩

/-- Every A byte of a PV MMA (A in Tensor Memory at `a < 256`) has a cell. -/
theorem pv_aCell {s : TcMma.OperandSpec} {a : Nat} (hD : s.descriptor = pvDesc)
    (haT : s.aTmem = some a) (ha : a < 256) {idx : Nat}
    (hi : idx < TcMma.Operand.bytes .a s.descriptor) : ∃ c, TcMma.aCell s idx = some c := by
  have hv := pvDesc_valid
  simp only [pvDesc] at hv
  unfold TcMma.aCell
  simp only [hD, pvDesc, haT, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.bytes,
    TcMma.Operand.rows, Option.bind_some] at hi ⊢
  simp [hv, TcMma.halfDatapath]
  simp at hi
  exact ⟨by omega, by omega, .inr (by omega)⟩

private theorem enc_k {st : Nat} (h : st < 2 ^ 18) (h16 : st % 16 = 0) :
    TcMma.SharedEncoded ⟨st, 0, 1024, 0, false, false, .b128⟩ := by
  refine ⟨h, ?_, ?_, h16, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem enc_mn {st : Nat} (h : st < 2 ^ 18) (h16 : st % 16 = 0) :
    TcMma.SharedEncoded ⟨st, 16384, 1024, 0, false, false, .b128⟩ := by
  refine ⟨h, ?_, ?_, h16, ?_, ?_⟩ <;> dsimp only <;> omega

/-- **A QK MMA passes the issue checks**: D at column `128 b` (`b < 2`), both operands K-major in
shared memory, words `(sa, sb)`. -/
theorem qk_issueShape {L : Launch} {i : EvId} {d : Nat} {s : TcMma.OperandSpec}
    {mask : List Nat}
    {sa sb : Nat} (hi : i.1 < L.threads) (hsa : sa < 2 ^ 18) (hsb : sb < 2 ^ 18)
    (h16a : sa % 16 = 0) (h16b : sb % 16 = 0) (hd : d = 0 ∨ d = 128)
    (hm : mask = [0, 0, 0, 0]) (hD : s.descriptor = qkDesc) (haT : s.aTmem = none)
    (hL : s.MatchesLaunch L (i.1 / L.block))
    (ha : s.a = ⟨sa, 0, 1024, 0, false, false, .b128⟩)
    (hb : s.b = ⟨sb, 0, 1024, 0, false, false, .b128⟩) : TcMma.IssueShape L i d s mask := by
  subst hm
  have hd' : d / 2 ^ 16 = 0 ∧ d % 2 ^ 16 = d := by rcases hd with rfl | rfl <;> decide
  refine ⟨hi, hD ▸ qkDesc_valid, hD ▸ (by decide), hL, ha ▸ enc_k hsa h16a, hb ▸ enc_k hsb h16b,
    hD ▸ .inl hd'.1, fun a h => by simp [haT] at h, ?_, ?_⟩
  · rw [hD, hd'.2]
    rcases hd with rfl | rfl <;> decide
  · intro op idx hidx
    cases op
    · exact .inl (qk_byteLoc (op := .a) hD (fun _ => haT) ha hidx)
    · exact .inl (qk_byteLoc (op := .b) hD (fun h => by cases h) hb hidx)

/-- **A PV MMA passes the issue checks**: D at column 256, A in Tensor Memory at `a < 256` in
the lane field of D, B MN-major with word `sb`. -/
theorem pv_issueShape {L : Launch} {i : EvId} {d : Nat} {s : TcMma.OperandSpec}
    {mask : List Nat}
    {sb a : Nat} (hi : i.1 < L.threads) (hsb : sb < 2 ^ 18) (h16b : sb % 16 = 0)
    (hd : d = 256) (hm : mask = [0, 0, 0, 0]) (hD : s.descriptor = pvDesc)
    (haT : s.aTmem = some a) (ha : a < 256) (same : s.a = s.b)
    (hL : s.MatchesLaunch L (i.1 / L.block))
    (hb : s.b = ⟨sb, 16384, 1024, 0, false, false, .b128⟩) : TcMma.IssueShape L i d s mask := by
  subst hm hd
  refine ⟨hi, hD ▸ pvDesc_valid, hD ▸ (by decide), hL, same ▸ hb ▸ enc_mn hsb h16b,
    hb ▸ enc_mn hsb h16b,
    hD ▸ .inl (by decide), fun a' h _ => by simp only [haT, Option.some.injEq] at h; omega,
    hD ▸ (by decide), ?_⟩
  · intro op idx hidx
    cases op
    · exact .inr ⟨rfl, pv_aCell hD haT ha hidx⟩
    · exact .inl (pv_bLoc hD hb hidx)

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5.Core (get_source)

@[expose] def zeroSite (p : Nat) := decide (p ∈ BarRow.fullZeroSites++BarRow.halfZeroSites)

private def zeroOpcode : Op → Bool
  | .barSync (.imm 0) true | .barSyncN (.imm 0) (.imm 128) true => true
  | _ => false

private theorem opcodes : (BarRow.fullZeroSites++BarRow.halfZeroSites).all
    (fun p => (kernel.code[p]?).any (fun ins => zeroOpcode ins.op))=true := by decide +kernel

/-- For ordinary events the decoded pc counts exactly one barrier-zero
arrival at every listed site and nowhere else. -/
theorem zero_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X) (hb : L.block=256)
    (get : X.get i=some e) (nu : ∀ f, e.kind≠.ub f) :
    Execution.isBarId 0 e=zeroSite e.pc := by
  cases test : zeroSite e.pc with
  | false =>
    cases bar : Execution.isBarId 0 e with
    | false => rfl
    | true =>
      obtain ⟨p,k⟩ := e
      cases k <;> simp [Execution.isBarId] at bar
      subst bar
      obtain ⟨_,one|full|half⟩ := recorded_bar hX hb get
      · cases one.1
      · exact (Bool.noConfusion (test.symm.trans
          (decide_eq_true (List.mem_append_left _ full.2.2))))
      · exact (Bool.noConfusion (test.symm.trans
          (decide_eq_true (List.mem_append_right _ half.2.2))))
  | true =>
    obtain ⟨f,bad⟩|⟨_,ins,_,_,code,fire⟩ := get_source hX get
    · exact (nu f bad).elim
    have hit := List.all_eq_true.mp opcodes e.pc (of_decide_eq_true test)
    rw [code] at hit
    change zeroOpcode ins.op=true at hit
    unfold zeroOpcode at hit
    split at hit <;> try contradiction
    · rename_i op
      rw [op] at fire
      have kind : e.kind=.bar 0 none .sync := congrArg Event.kind fire.1
      simp [Execution.isBarId,kind]
    · rename_i op
      rw [op] at fire
      have kind := fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide)
        (by decide) (by decide) (by rw [hb]; decide) fire
      have shape := congrArg Event.kind kind
      simp [Execution.isBarId,shape]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5.Core (get_source)

/-- The positions of the `setmaxnreg` instructions. -/
@[expose] def requestPcs : List Nat := [27,574,2333,2336,2337,2344,2420,2422,2555,2847]

/-- The direction and count of the `setmaxnreg` at a position. -/
@[expose] def requestAt (pc : Nat) : Option (Bool × Nat) :=
  match kernel.code[pc]? with
  | some ins => match ins.op with
    | .setMaxReg inc n => some (inc,n)
    | _ => none
  | none => none

@[expose] def reqCheckSite (x : Instr × Nat) : Bool :=
  match x.1.op with
  | .setMaxReg _ n => decide (x.2 ∈ requestPcs) && SetMaxNReg.validCount n
  | _ => !decide (x.2 ∈ requestPcs)

theorem reqChecked : kernel.code.zipIdx.all reqCheckSite = true := by decide +kernel

/-- A step fired at a position produces a request exactly at the listed positions, with the
direction and count of the instruction. -/
theorem request_fires {A L g t pc e o ins} (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    SetMaxNReg.isRequest e = decide (pc ∈ requestPcs) ∧
      ∀ inc n inst, e.kind = .setMaxReg inc n inst → requestAt pc = some (inc,n) := by
  have h := List.all_eq_true.mp reqChecked (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  have key : requestAt pc = match ins.op with | .setMaxReg inc n => some (inc,n) | _ => none := by
    simp only [requestAt,hc]
    rfl
  simp only [reqCheckSite] at h
  cases hop : ins.op with
  | setMaxReg inc n =>
    rw [hop] at h hf
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨inst,rfl⟩ := fires_of_setMaxReg_op h.2 hf
    refine ⟨by simp [SetMaxNReg.isRequest,h.1],fun i m _ hk => ?_⟩
    simp only [Kind.setMaxReg.injEq] at hk
    obtain ⟨rfl,rfl,-⟩ := hk
    simp [key,hop]
  | _ =>
    have none_ : ∀ inc n inst, e.kind ≠ .setMaxReg inc n inst := fun inc n inst hk => by
      have := fires_setMaxReg_op hf hk
      rw [hop] at this
      cases this
    have not_ : pc ∉ requestPcs := by
      rw [hop] at h
      simpa using h
    refine ⟨?_,fun inc n inst hk => (none_ inc n inst hk).elim⟩
    obtain ⟨p,k⟩ := e
    cases k <;> simp [SetMaxNReg.isRequest,not_]
    rename_i inc n inst
    exact none_ inc n inst rfl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- What an event at position `p` with `c` barrier-1 events and `r` register requests before it
satisfies: the position of each request fixes `c` and `r` (the dispatch loop's, up to the round),
a barrier-1 event after zero or two barrier-1 events follows one or two requests, and an exit
follows three barrier-1 events. -/
@[expose] def ledgerOk (p c r : Nat) : Bool :=
  (!decide (p ∈ requestPcs) ||
    (p == 27 && c == 0 && r == 0) || (p == 574 && c == 1 && r == 1) ||
    (p == 2847 && c == 3 && r == 2) || (p == 2337 && r % 3 == 0) ||
    ((p == 2333 || p == 2344 || p == 2422) && c == 1 && r == 1) ||
    ((p == 2336 || p == 2420 || p == 2555) && c == 3 && r == 2)) &&
  (!decide (p ∈ barOneSites) ||
    ((c != 0 || decide (1 ≤ r)) && (c != 2 || decide (2 ≤ r)))) &&
  (p != 2855 || decide (3 ≤ c))

/-- The requests of the default partition. -/
@[expose] def dataReq (p : Nat) : Bool := p == 27 || p == 574 || p == 2847

/-- The requests of the worker warps. -/
@[expose] def workerReq (p : Nat) : Bool := [2333,2336,2337,2344,2420,2422,2555].contains p

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The clocks of the generations of the whole-CTA barrier

Barrier 1 has four generations in a launch: the publication of the roles (281), the setup of
the loop (289), the end of the loop (`finish + 276`) and the second dispatch round
(`finish + 288`). Every role's state at a rendezvous of the barrier is at the clock of its
generation, and its other states with `n` earlier rendezvous are earlier than generation `n`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The half-CTA rendezvous of the Softmax loop. -/
@[expose] def loopBarPcs : List Nat := [999, 1012, 2241, 2251, 2326]

/-- The clock of generation `n` of barrier 1. -/
@[expose] def barCap (n : Nat) : Nat :=
  if n = 0 then Slots.publish else if n = 1 then Slots.reuse
  else if n = 2 then Slots.finish + 276 else Slots.finish + 288

theorem barCap_lt {a b : Nat} (h : a < b) (hb : b ≤ 3) : barCap a < barCap b := by
  unfold barCap Slots.publish Slots.reuse Slots.finish Slots.frame Slots.stride
  split_ifs <;> omega

theorem barCap_le {a b : Nat} (h : a ≤ b) (hb : b ≤ 3) : barCap a ≤ barCap b := by
  rcases Nat.lt_or_ge a b with h | h'
  · exact (barCap_lt h hb).le
  · rw [Nat.le_antisymm h h']

/-- **What a role says about its states' clocks against barrier 1**: a state with `n ≤ 3`
earlier rendezvous is at or before generation `n`, strictly unless it stands at a rendezvous,
where it is exactly at it. -/
@[expose] def BarCapAt (time pc phase : Nat) : Prop :=
  (pc ∈ barOneSites → phase ≤ 3) ∧ (phase ≤ 3 → time ≤ barCap phase ∧
    (pc ∈ barOneSites → time = barCap phase) ∧ (pc ∉ barOneSites → time < barCap phase))

/-- **The lower clock of a state after `phase` rendezvous of barrier 1**: it is later than the
generation it has passed. -/
@[expose] def BarLow (time phase : Nat) : Prop := 1 ≤ phase → phase ≤ 4 → barCap (phase - 1) < time

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.RegSchedule -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The direction and count of the request at a position, as a table. -/
@[expose] def requestSched (p : Nat) : Bool × Nat :=
  if p == 2333 || p == 2344 || p == 2422 then (false,24) else (true,256)

theorem requestAt_sched {p} (h : p ∈ requestPcs) : requestAt p = some (requestSched p) := by
  simp only [requestPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Every request of the kernel is `inc 256` or `dec 24`. -/
theorem requestAt_cases {p inc n} (h : requestAt p = some (inc,n)) :
    (inc = true ∧ n = 256) ∨ (inc = false ∧ n = 24) := by
  have mem : p ∈ requestPcs := by
    by_contra no
    have key : ∀ q, q ∉ requestPcs → requestAt q = none := by
      intro q hq
      unfold requestAt
      cases hc : kernel.code[q]? with
      | none => rfl
      | some ins =>
        have := List.all_eq_true.mp reqChecked (ins,q) (List.mem_zipIdx_iff_getElem?.mpr hc)
        cases hop : ins.op <;> simp_all [reqCheckSite]
    rw [key p no] at h
    cases h
  rw [requestAt_sched mem] at h
  have := Option.some.inj h
  simp only [requestSched] at this
  split at this <;> simp_all

theorem dataReq_mem {p} (h : dataReq p = true) : p ∈ requestPcs := by
  simp only [dataReq,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl <;> decide

theorem workerReq_mem {p} (h : workerReq p = true) : p ∈ requestPcs := by
  simp only [workerReq,List.contains_cons,List.contains_nil,Bool.or_false,
    Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem dataReq_sched {p} (h : dataReq p = true) : requestSched p = (true,256) := by
  simp only [dataReq,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl <;> decide

/-- Requests of equal ordinal made by workers have one direction and count. -/
theorem worker_class {p q c d r} (hp : workerReq p = true) (hq : workerReq q = true)
    (hl : ledgerOk p c r = true) (hm : ledgerOk q d r = true) :
    requestSched p = requestSched q := by
  simp only [workerReq,List.contains_cons,List.contains_nil,Bool.or_false,
    Bool.or_eq_true,beq_iff_eq] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [ledgerOk,requestSched,requestPcs,barOneSites]

/-- A request that is not the loop head's and has a predecessor follows one barrier-1 event and
one request, or three and two. -/
theorem ledger_request {p c r} (h : ledgerOk p c r = true) (hp : p ∈ requestPcs) (ne : p ≠ 2337)
    (pos : 0 < r) : (c = 1 ∧ r = 1) ∨ (c = 3 ∧ r = 2) := by
  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simp only [hp,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq] at h1
  simp only [requestPcs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

/-- A barrier-1 event after none or two barrier-1 events follows one or two requests. -/
theorem ledger_barrier {p c r} (h : ledgerOk p c r = true) (hb : p ∈ barOneSites) :
    (c = 0 → 1 ≤ r) ∧ (c = 2 → 2 ≤ r) := by
  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  simp only [hb,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,ne_eq,decide_eq_true_eq] at h1
  omega

/-- The request at the head of the dispatch loop is the one the assumption exempts. -/
theorem head_exempt : ¬ (Assumptions.all.all (fun a => !a.regSyncExempt 2337) = true) := by
  decide +kernel

/-- The position of the request of a warp with `r` requests before it: the default partition's by
the ordinal, a worker's by the round's phase and its warp (4 and 5 idle, 6 loader, 7 MMA). -/
@[expose] def reqPcOf (w r : Nat) : Nat :=
  if w < 4 then (if r = 0 then 27 else if r = 1 then 574 else 2847)
  else if r % 3 = 0 then 2337
  else if r % 3 = 1 then (if w = 6 then 2344 else if w = 7 then 2422 else 2333)
  else (if w = 6 then 2420 else if w = 7 then 2555 else 2336)

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.SoftLane -/

section

public section

/-! # What a softmax lane works on

The thread `t` of a CTA takes the row `t % 16 + t / 32 % 4 * 16` of the score tile (token
`row / 6`, head `row % 6` of the CTA's head group) and the 64 columns from `t / 16 % 2 * 64` of each
block. In round `i` the block is `splits * i + x`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The row of the score tile of the thread `t` of a CTA. -/
@[expose] def softRow (t : Nat) : Nat := t % 16 + t / 32 % 4 * 16

/-- The key of the column `j` of the thread's half in round `i`. -/
@[expose] def laneKey (Q : Params) (L : Launch) (g i j : Nat) : Nat :=
  128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) + 64 * (g % L.block / 16 % 2) + j

/-- The head of the thread's row. -/
@[expose] def laneHead (L : Launch) (g : Nat) : Nat :=
  (L.ctaidOf (g / L.block)).get .y * 6 + softRow (g % L.block) % 6

/-- The specification's score of the thread's row and the key of column `j` in round `i`. -/
@[expose] noncomputable def laneScore (Q : Params) (L : Launch) (g i j : Nat) : ℝ :=
  score Q ((L.ctaidOf (g / L.block)).get .z) (softRow (g % L.block) / 6) (laneHead L g)
    (laneKey Q L g i j)

/-- The specification's bias of the same. -/
@[expose] noncomputable def laneBias (Q : Params) (L : Launch) (g i j : Nat) : ℝ :=
  bias Q ((L.ctaidOf (g / L.block)).get .z) (softRow (g % L.block) / 6) (laneHead L g)
    (laneKey Q L g i j)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What a query half is

Half `j` of lane `tid` is the element of the query tensor at the row `qTileRow tid (j / 16)` of
the tile (token `row / 6`, head `6 y + row % 6` of the CTA's head block) and the column `qDim`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The tile row of the group `gp` of lane `tid`. -/
@[expose] def qTileRow (tid gp : Nat) : Nat := tid / 8 % 16 + 16 * gp

/-- The query element at tile row `row` and column `d` of the CTA `c`. -/
@[expose] noncomputable def qMat (Q : Params) (L : Launch) (c row d : Nat) : ℝ :=
  Q.q (Q.qStart ((L.ctaidOf c).get .z) + row / 6) ((L.ctaidOf c).get .y * 6 + row % 6) d

/-- The column of half `j` of lane `tid`. -/
@[expose] def qDim (tid j : Nat) : Nat := 8 * (tid % 8) + j % 16 % 8 + 64 * (j % 16 / 8)

/-- The element half `j` of thread `g` holds. -/
@[expose] noncomputable def qElem (Q : Params) (L : Launch) (g j : Nat) : ℝ :=
  qMat Q L (g / L.block) (qTileRow (g % L.block) (j / 16)) (qDim (g % L.block) j)

/-- **A row loads**: it is a row of the tile and its token is a valid token of the request. -/
@[expose] def QRowValid (Q : Params) (L : Launch) (c row : Nat) : Prop :=
  row < 60 ∧ row / 6 < Q.qLen ((L.ctaidOf c).get .z)

/-- **A row group loads.** -/
@[expose] def QValid (Q : Params) (L : Launch) (g gp : Nat) : Prop :=
  QRowValid Q L (g / L.block) (qTileRow (g % L.block) gp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What the score loads of a lane return

The score load of the poll round `r + 1` returns, for a row that loads, the specification's scores
of the lane's row and the keys of its half of the block of round `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- **The score loads of thread `g` return the specification's scores.** -/
@[expose] def ScoreEv (Q : Params) (L : Launch) (g : Nat) (X : Execution) : Prop :=
  ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
    QRowValid Q L (g / L.block) (softRow (g % L.block)) → ∀ j < 64,
      vals[j]? = some (.float .f32 (laneScore Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1) j))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What the bias loads of a lane return

The bias load of column `j` of the preloads (pc `680 + 2 j`) returns the specification's bias of
the key of the round the polls of `s_ready` before it count, the loop's (pc `1124 + 2 j`) that of
the next round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- **The bias loads of thread `g` return the specification's biases.** -/
@[expose] def BiasEv (Q : Params) (L : Launch) (g : Nat) (X : Execution) : Prop :=
  ∀ k pc a bs j, j < 64 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    (pc = 680 + 2 * j → rebuild 3 bs =
      .ok (Value.float .bf16 (laneBias Q L g (V5.pollRound 1257 ((X.tr g).take k)) j))) ∧
    (pc = 1124 + 2 * j → rebuild 3 bs =
      .ok (Value.float .bf16 (laneBias Q L g (V5.pollRound 1257 ((X.tr g).take k) + 1) j)))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The fold of the lane's row

The fold's state after `n` blocks and the block of round `n` for the row of a thread, in the
kernel's domain. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The fold's state of the lane's row after `n` blocks. -/
@[expose] noncomputable def laneSt (Q : Params) (L : Launch) (g n : Nat) : Lib.SoftFold.St :=
  Lib.SoftRow.kSt Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) 0 n

/-- The lane's block of the round `n`. -/
@[expose] noncomputable def laneBlk (Q : Params) (L : Launch) (g n : Nat) : List (ℝ × ℝ) :=
  Lib.SoftRow.kBlk Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) 0 n

theorem laneSt_succ (Q : Params) (L : Launch) (g n : Nat) :
    laneSt Q L g (n + 1) =
      SoftFold.step (Q.scale * log2eF32) (laneBlk Q L g n) (laneSt Q L g n) :=
  Lib.SoftRow.kSt_succ _ _ _ _ _ _ _

theorem laneSt_zero (Q : Params) (L : Launch) (g : Nat) : (laneSt Q L g 0).m = ⊥ := rfl

/-- **The probability word of column `c` of the lane's half in round `i`**: the exponential of
the visible key's score relative to the maximum the round uses, zero for a key not seen. -/
@[expose] noncomputable def lanePw (Q : Params) (L : Launch) (g i c : Nat) : ℝ :=
  if laneKey Q L g i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) + softRow (g % L.block) / 6 then
    pExp (Q.scale * log2eF32) (mUseOf (Q.scale * log2eF32) (laneBlk Q L g i) (laneSt Q L g i))
      (laneBias Q L g i c * (1 / Q.scale) + laneScore Q L g i c, 0)
  else 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- Coordinates in the kernel's grid of unit clusters, numbered with request fastest. -/
theorem coordinates {Q L m} (hp : Pre Q L m) {c : Nat} (hc : c<L.grid) :
    L.ctaidOf c = ⟨c/(kvHeads*Q.b),c/Q.b%kvHeads,c%Q.b⟩ := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces,hp.clusterNctaid]
    rfl
  have hcn : c<L.nclusters := hp.nclusters ▸ hc
  simp only [Launch.ctaidOf,Launch.placeOf,Launch.clusterCtaidOf,Launch.clusterOfCta_unit hs hcn,
    Launch.rankOfCta_unit hs hcn,hp.clusterPlaces,hp.clusterNctaid,hp.gridShape,
    ClusterPlace.uniform,Dim3.coord]
  simp

theorem coordinate_bounds {Q L m g} (hp : Pre Q L m) (hg : g<L.threads) :
    let co := L.ctaidOf (g/L.block)
    co.get .x < Q.splits ∧ co.get .y < kvHeads ∧ co.get .z < Q.b := by
  have hc : g/L.block<L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg)
  dsimp only
  rw [coordinates hp hc]
  refine ⟨Nat.div_lt_of_lt_mul ?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ hp.bPos⟩
  simpa [hp.grid,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

abbrev row (T : Nat) : Nat := T % 16 + T / 32 % 4 * 16
abbrev tokOf (T : Nat) : Nat := row T * 43 / 256
abbrev remOf (T : Nat) : Nat := row T - tokOf T * 6
@[expose] def rowM (tid : Nat) : Nat := 16 * (tid / 32 % 4) + tid % 16
@[expose] def tokM (tid : Nat) : Nat := rowM tid / 6

theorem rowM_eq (T : Nat) : row T = rowM T := by
  unfold row rowM
  omega

theorem rowM_lt (T : Nat) : rowM T < 64 := by
  unfold rowM
  omega

theorem tokOf_eq (T : Nat) : tokOf T = tokM T := by
  have key : ∀ x : Nat, x < 64 → x * 43 / 256 = x / 6 := by decide
  unfold tokOf tokM
  rw [rowM_eq]
  exact key _ (rowM_lt T)

theorem remOf_eq (T : Nat) : remOf T = rowM T % 6 := by
  unfold remOf
  rw [tokOf_eq, rowM_eq]
  unfold tokM
  omega

variable {Q : Params}

theorem oLoc_range (s t h d : Nat) (hs : s < Q.splits) (ht : t < Q.nTok) (hh : h < heads)
    (hd : d < headDim) :
    Q.oBase ≤ (oLoc Q s t h d).addr ∧ (oLoc Q s t h d).addr + 4 ≤ Q.oBase + oBytes Q := by
  have h1 : s * Q.nTok + t + 1 ≤ Q.splits * Q.nTok := by
    have := Nat.mul_le_mul_right Q.nTok (show s + 1 ≤ Q.splits by omega)
    rw [Nat.succ_mul] at this
    omega
  have hh' : h < 12 := hh
  have hd' : d < 128 := hd
  have h2 : (s * Q.nTok + t) * 12 + h + 1 ≤ Q.splits * Q.nTok * 12 := by nlinarith
  have h3 : ((s * Q.nTok + t) * 12 + h) * 128 + d + 1 ≤ Q.splits * Q.nTok * 12 * 128 := by
    nlinarith
  simp only [oLoc, oBytes, heads, headDim]
  constructor
  · omega
  · have : 4 * Q.splits * Q.nTok * 12 * 128 = 4 * (Q.splits * Q.nTok * 12 * 128) := by ring
    omega

/-- The `LsePart` element is inside the array. -/
theorem lseLoc_range (s t h : Nat) (hs : s < Q.splits) (ht : t < Q.nTok) (hh : h < heads) :
    Q.lseBase ≤ (lseLoc Q s t h).addr ∧
      (lseLoc Q s t h).addr + 4 ≤ Q.lseBase + lseBytes Q := by
  have h1 : s * Q.nTok + t + 1 ≤ Q.splits * Q.nTok := by
    have := Nat.mul_le_mul_right Q.nTok (show s + 1 ≤ Q.splits by omega)
    rw [Nat.succ_mul] at this
    omega
  have hh' : h < 12 := hh
  have h2 : (s * Q.nTok + t) * 12 + h + 1 ≤ Q.splits * Q.nTok * 12 := by nlinarith
  simp only [lseLoc, lseBytes, heads]
  constructor
  · omega
  · have : 4 * Q.splits * Q.nTok * 12 = 4 * (Q.splits * Q.nTok * 12) := by ring
    omega
theorem blk_lt {Q : Params} {r s i : Nat} (hs : 0 < Q.splits)
    (h : i < Q.numIters r s) : s + i * Q.splits < Q.blocks r := by
  unfold Params.numIters at h
  have h1 := (Nat.le_div_iff_mul_le hs).mp (show i + 1 ≤ _ from h)
  have h2 : (i + 1) * Q.splits = i * Q.splits + Q.splits := by ring
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.FoldPw -/

section

-- domain: valid-rows
public section

/-! # The fold's probability words against the lane's

The fold's words of a row (`FoldWords`) as one function of the CTA, the round, the row and the key,
independent of the dimension, and the lane's words (`lanePw`) are its values. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX Finset SoftRow SoftFold Classical

theorem blockMax_fst : ∀ (a b : List (ℝ × ℝ)), a.map Prod.fst = b.map Prod.fst →
    blockMax a = blockMax b
  | [], [], _ => rfl
  | p :: a, q :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [blockMax, List.foldr_cons] at *
    rw [h.1]
    congr 1
    exact blockMax_fst a b h.2
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem kBlk_fst (P : Params) (r s tok h d d' i : Nat) :
    (kBlk P r s tok h d i).map Prod.fst = (kBlk P r s tok h d' i).map Prod.fst := by
  simp [kBlk, blockList, pair, List.map_map, Function.comp_def]

theorem run_m_fst (sl : ℝ) : ∀ (as bs : List (List (ℝ × ℝ))) (st st' : St),
    List.Forall₂ (fun a b => a.map Prod.fst = b.map Prod.fst) as bs → st.m = st'.m →
    ((as.foldl (fun st blk => step sl blk st) st).m) =
      ((bs.foldl (fun st blk => step sl blk st) st').m)
  | [], [], _, _, _, h => h
  | a :: as, b :: bs, st, st', hf, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp hf
    simp only [List.foldl_cons]
    refine run_m_fst sl as bs _ _ h2 ?_
    simp only [step, h, blockMax_fst a b h1]
  | [], _ :: _, _, _, hf, _ => by cases hf
  | _ :: _, [], _, _, hf, _ => by cases hf

theorem kSt_m (P : Params) (r s tok h d d' n : Nat) :
    (kSt P r s tok h d n).m = (kSt P r s tok h d' n).m := by
  unfold kSt SoftFold.run
  refine run_m_fst _ _ _ _ _ ?_ rfl
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun x _ => kBlk_fst P r s tok h d d' x

theorem mUse_d (P : Params) (r s tok h d d' i : Nat) :
    mUseOf (P.scale * log2eF32) (kBlk P r s tok h d i) (kSt P r s tok h d i) =
      mUseOf (P.scale * log2eF32) (kBlk P r s tok h d' i) (kSt P r s tok h d' i) := by
  unfold mUseOf
  rw [blockMax_fst _ _ (kBlk_fst P r s tok h d d' i), kSt_m P r s tok h d d' i]

theorem alpha_d (P : Params) (r s tok h d d' i : Nat) :
    stepAlpha (P.scale * log2eF32) (kBlk P r s tok h d i) (kSt P r s tok h d i) =
      stepAlpha (P.scale * log2eF32) (kBlk P r s tok h d' i) (kSt P r s tok h d' i) := by
  unfold stepAlpha
  rw [blockMax_fst _ _ (kBlk_fst P r s tok h d d' i), kSt_m P r s tok h d d' i]

theorem mem_blockKeys {P : Params} {r s tok i κ : Nat} (hs : 0 < P.splits)
    (hi : i < P.numIters r s) (hk : κ < 128) :
    128 * (P.splits * i + s) + κ ∈ blockKeys P r s tok i ↔
      128 * (P.splits * i + s) + κ ≤ P.past r + tok := by
  have hb := blk_lt hs hi
  have hm : P.splits * i = i * P.splits := Nat.mul_comm _ _
  unfold blockKeys keys
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
  simp only [Params.inSplit]
  have hq : (128 * (P.splits * i + s) + κ) / 128 = P.splits * i + s := by omega
  rw [hq]
  constructor
  · rintro ⟨⟨-, -, h⟩, -⟩
    exact h
  · intro h
    refine ⟨⟨by omega, ⟨by omega, ?_, by omega⟩, h⟩, by omega⟩
    rw [Nat.add_sub_cancel]
    exact Nat.mul_mod_right _ _

/-- **The fold's probability word** of the CTA `c`, the round `b`, the tile row and the key `κ`
of the block. -/
@[expose] noncomputable def foldPw (Q : Params) (L : Launch) (c b row κ : Nat) : ℝ :=
  if 128 * (Q.splits * b + (L.ctaidOf c).get .x) + κ ∈
      blockKeys Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6) b then
    pExp (Q.scale * log2eF32) (mUseOf (Q.scale * log2eF32)
      (kBlk Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
        ((L.ctaidOf c).get .y * 6 + row % 6) 0 b)
      (kSt Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
        ((L.ctaidOf c).get .y * 6 + row % 6) 0 b))
      (keyPair Q ((L.ctaidOf c).get .z) (row / 6) ((L.ctaidOf c).get .y * 6 + row % 6) 0
        (128 * (Q.splits * b + (L.ctaidOf c).get .x) + κ))
  else 0

/-- **The fold's rescale factor** of the CTA `c`, the round `b` and the tile row. -/
@[expose] noncomputable def foldAl (Q : Params) (L : Launch) (c b row : Nat) : ℝ :=
  stepAlpha (Q.scale * log2eF32)
    (kBlk Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
      ((L.ctaidOf c).get .y * 6 + row % 6) 0 b)
    (kSt Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
      ((L.ctaidOf c).get .y * 6 + row % 6) 0 b)

/-- **The lane's probability word is the fold's** for a block of the row. -/
theorem lanePw_eq (Q : Params) (L : Launch) (g i c : Nat) (hs : 0 < Q.splits)
    (hsc : 0 < Q.scale)
    (hi : i < Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x))
    (hc : c < 64) :
    lanePw Q L g i c = foldPw Q L (g / L.block) i (softRow (g % L.block))
      (64 * (g % L.block / 16 % 2) + c) := by
  have key : laneKey Q L g i c = 128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) +
      (64 * (g % L.block / 16 % 2) + c) := by
    unfold laneKey; omega
  have hmem := mem_blockKeys (tok := softRow (g % L.block) / 6) hs hi
    (show 64 * (g % L.block / 16 % 2) + c < 128 by omega)
  unfold lanePw foldPw
  rw [key]
  by_cases hv : 128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) +
      (64 * (g % L.block / 16 % 2) + c) ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
        softRow (g % L.block) / 6
  · simp only [hv, hmem.mpr hv, ite_true]
    have hne := hsc.ne'
    unfold pExp keyPair pair
    simp only [laneHead, laneBlk, laneSt]
    congr 3
    unfold laneBias laneScore laneHead laneKey
    simp only [add_assoc]
    field_simp
    ring
  · have hn : ¬ (128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) +
        (64 * (g % L.block / 16 % 2) + c) ∈ blockKeys Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) (softRow (g % L.block) / 6) i) := fun h => hv (hmem.mp h)
    simp only [hv, hn, ite_false]

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.KvSlab -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (readBits_b32)
open PTX.V5.Core (b32)
open PTX
open PTX.V5.Core (b32 readBits_b32)

noncomputable section

/-- **A tensor issue is the copy of a box of an existing slab** into the CTA `cta` at a
1024-aligned destination: the `kv_rows` map, the K or V half-head column of a KV head, and the
physical row of the slab the block table gives. -/
@[expose] def KvSlab (Q : Params) (cta : Nat) (sp : TensorCopy.Spec) : Prop :=
  ∃ dst bar r s kvh isV hh, r < Q.b ∧ s < 2 * Q.blocks r ∧ kvh < kvHeads ∧ isV ≤ 1 ∧ hh ≤ 1 ∧
    dst % 1024 = 0 ∧ sp = kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r s * Q.pageRows + kvh * Q.headRows) dst bar

/-- **A unicast tile load of the `kv_rows` map from two registers is the `kvCopySpec` of their
words.** -/
theorem kvCopySpec_of_load {Q : Params} {L : Launch} {g : Nat} {t : TState}
    {dst mb r0 r1 x0 x1 a : Nat} {moff : Int} {map : Opnd} {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t false false dst 0 map [.reg r0, .reg r1] mb moff .tile = .ok (a, s))
    (desc : (⟨s.outer, s.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩)
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1)) (hx0 : x0 < 2 ^ 31)
    (hx1 : x1 < 2 ^ 31) : ∃ cta d, s = kvCopySpec Q cta x0 x1 d s.mbar := by
  have hv := tensorLoadCopy_origin_all h (vs := [BitVec.ofNat 64 x0, BitVec.ofNat 64 x1]) (by
    simp only [List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega),
      readBits_b32 h1 (by omega), bind, Except.bind, pure, Except.pure])
  obtain ⟨hbox, hca, hgrp⟩ := tensor_copy_box h
  obtain ⟨-, -, -, -, -, -, hrows⟩ := tensorLoadCopy_ok h
  obtain ⟨sp0, _⟩ := V5.Domain.sharedEffAddr_local hbox
  obtain ⟨⟨n, d, o, base, rows⟩, bar, cl, gr⟩ := s
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj desc
  have key : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = i32 x :=
    fun x hx => by
      unfold i32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  have rn : rows = none := hrows.2 rfl
  obtain ⟨sp, cta', ad⟩ := base
  refine ⟨cta', ad, ?_⟩
  change sp = .shared at sp0
  subst sp0
  change cl = false at hca
  change gr = (if false = true then .two else .one) at hgrp
  subst rn hca hgrp
  have orig : o = ![i32 x0, i32 x1] := by
    funext i
    refine (hv i).trans ?_
    fin_cases i
    exacts [key x0 hx0, key x1 hx1]
  simp [kvCopySpec, orig]

/-- The box origin of a slab of the CTA's request, for the CTA's KV head, is below `2 ^ 31`. -/
theorem kv_coord_lt {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {sl isV hh : Nat}
    (hp : Pre Q L m) (hg : g < L.threads)
    (hsl : sl < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z)) (hV : isV ≤ 1) (hH : hh ≤ 1) :
    (L.ctaidOf (g / L.block)).get .y < kvHeads ∧
    (L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh < 2 ^ 31 ∧
    Q.page ((L.ctaidOf (g / L.block)).get .z) sl * Q.pageRows +
      (L.ctaidOf (g / L.block)).get .y * Q.headRows < 2 ^ 31 := by
  obtain ⟨-, hy, hz⟩ := coordinate_bounds hp hg
  have hin := hp.slabInside _ hz sl hsl _ hy
  have hr2 := hp.rowsRange
  have hc1 := hp.kvCols _ hy
  have hs2 := hp.slotStrideRange
  unfold headDim at hc1
  unfold kvHeads at hy ⊢
  exact ⟨hy, by omega, by omega⟩

/-- **The tile load of the slab `sl` of the CTA's request**: the registers hold the column of
half `hh` of the K (`isV = 0`) or V tile of the CTA's KV head and the physical row of the slab,
and the box lands at the address `D` of the CTA. -/
theorem kvCopy_of_load {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {t : TState}
    {dst mb r0 r1 a x0 x1 : Nat} {moff : Int} {map : Opnd} {s : TensorCopy.Spec}
    {cta D sl isV hh : Nat} (hp : Pre Q L m) (hg : g < L.threads)
    (h : tensorLoadCopy L g t false false dst 0 map [.reg r0, .reg r1] mb moff .tile = .ok (a, s))
    (desc : (⟨s.outer, s.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩)
    (hsl : sl < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z)) (hV : isV ≤ 1) (hH : hh ≤ 1)
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (e0 : x0 = (L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh)
    (e1 : x1 = Q.page ((L.ctaidOf (g / L.block)).get .z) sl * Q.pageRows +
      (L.ctaidOf (g / L.block)).get .y * Q.headRows)
    (hb : s.sharedBase = ⟨.shared, cta, D⟩) :
    s = kvCopySpec Q cta ((L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh)
      (Q.page ((L.ctaidOf (g / L.block)).get .z) sl * Q.pageRows +
        (L.ctaidOf (g / L.block)).get .y * Q.headRows) D s.mbar := by
  obtain ⟨-, c0, c1⟩ := kv_coord_lt hp hg hsl hV hH
  subst e0 e1
  obtain ⟨cta', d', hsp⟩ := kvCopySpec_of_load h desc h0 h1 c0 c1
  rw [hsp] at hb
  obtain ⟨rfl, rfl⟩ : cta' = cta ∧ d' = D := by simpa [kvCopySpec] using hb
  exact hsp

/-- **A tile load of a slab is a `KvSlab`** when its destination is 1024-aligned. -/
theorem kvSlab_of_load {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {t : TState}
    {dst mb r0 r1 a x0 x1 : Nat} {moff : Int} {map : Opnd} {s : TensorCopy.Spec}
    {cta D sl isV hh : Nat} (hp : Pre Q L m) (hg : g < L.threads)
    (h : tensorLoadCopy L g t false false dst 0 map [.reg r0, .reg r1] mb moff .tile = .ok (a, s))
    (desc : (⟨s.outer, s.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩)
    (hsl : sl < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z)) (hV : isV ≤ 1) (hH : hh ≤ 1)
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (e0 : x0 = (L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh)
    (e1 : x1 = Q.page ((L.ctaidOf (g / L.block)).get .z) sl * Q.pageRows +
      (L.ctaidOf (g / L.block)).get .y * Q.headRows)
    (hb : s.sharedBase = ⟨.shared, cta, D⟩) (hD : D % 1024 = 0) : KvSlab Q cta s := by
  obtain ⟨hy, -, -⟩ := kv_coord_lt hp hg hsl hV hH
  have hsp := kvCopy_of_load hp hg h desc hsl hV hH h0 h1 e0 e1 hb
  exact ⟨D, s.mbar, _, sl, _, isV, hh, (coordinate_bounds hp hg).2.2, hsl, hy, hV, hH, hD, hsp⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.StoreIndex -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The token index of a split fits a signed word with room for the padding rows. -/
theorem split_index_small (hp : Pre Q L m) {s : Nat} (hs : s < Q.splits) :
    Q.nTok * s + 11 < 2^31 := by
  have out := hp.outRange
  have pos := hp.nTokPos
  have h1 : Q.nTok * s ≤ Q.splits * Q.nTok := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (le_of_lt hs)
  have h2 : Q.splits * Q.nTok ≤ Q.splits * Q.nTok * (heads * headDim) :=
    Nat.le_mul_of_pos_right _ (by decide)
  have h3 : Q.splits * Q.nTok * (heads * headDim) = Q.splits * Q.nTok * heads * headDim := by ring
  have h4 : heads * headDim = 1536 := by decide
  rw [h4] at h2 h3
  omega

/-- The element index of a stored word, and the byte address it names, stay below the
array end: `oLoc` of a valid row. -/
theorem output_word_small (hp : Pre Q L m) {s n h d : Nat} (hs : s < Q.splits)
    (hh : h < heads) (hd : d < headDim) (tn : n < Q.nTok) :
    ((s * Q.nTok + n) * heads + h) * headDim + d < 2^31 := by
  have out := hp.outRange
  have h1 : s * Q.nTok + n + 1 ≤ Q.splits * Q.nTok := by
    have := Nat.mul_le_mul_right Q.nTok (show s + 1 ≤ Q.splits by omega)
    rw [Nat.succ_mul] at this
    omega
  have hh' : h < 12 := hh
  have hd' : d < 128 := hd
  have h2 : (s * Q.nTok + n) * 12 + h + 1 ≤ Q.splits * Q.nTok * 12 := by nlinarith
  have h3 : ((s * Q.nTok + n) * 12 + h) * 128 + d + 1 ≤
      Q.splits * Q.nTok * 12 * 128 := by nlinarith
  have out' : Q.splits * Q.nTok * 12 * 128 < 2^31 := by simpa [heads, headDim] using out
  simp only [heads, headDim]
  omega

/-- The address a register holds for output word `j`, as `oLoc` places it. -/
theorem word_address (hp : Pre Q L m) {s f tok h hb j : Nat} (hs : s < Q.splits)
    (hh : h < 12) (tn : f + tok < Q.nTok) (hbit : hb < 2) (hj : j < 64) :
    (Q.oBase + sx ((((f + (Q.nTok * s + tok)) * 12 + h) % 2^32) * 128 % 2^32) * 4 +
      hb * 256 + 4 * j) % 2^64 =
      (oLoc Q s (f + tok) h (64 * hb + j)).addr ∧ (oLoc Q s (f + tok) h (64 * hb + j)).addr < 2^64
      ∧ (oLoc Q s (f + tok) h (64 * hb + j)).addr % 4 = 0 := by
  have bd := output_word_small hp (h := h) (d := 127) hs (by simp only [heads]; omega)
    (by simp only [headDim]; omega) tn
  simp only [heads, headDim] at bd
  have rng := oLoc_range (Q := Q) s (f + tok) h (64 * hb + j) hs tn (by simp only [heads]; omega)
    (by simp only [headDim]; omega)
  have o := hp.oRange
  have al := hp.oAlign
  have e1 : (f + (Q.nTok * s + tok)) * 12 + h = (s * Q.nTok + (f + tok)) * 12 + h := by ring
  have tb : ((f + (Q.nTok * s + tok)) * 12 + h) * 128 < 2^31 := by rw [e1]; omega
  have small : (((f + (Q.nTok * s + tok)) * 12 + h) % 2^32) * 128 % 2^32 =
      ((f + (Q.nTok * s + tok)) * 12 + h) * 128 := by
    rw [Nat.mod_eq_of_lt (show (f + (Q.nTok * s + tok)) * 12 + h < 2^32 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [small, sx_small tb]
  simp only [oLoc] at rng ⊢
  simp only [heads, headDim] at rng ⊢
  rw [e1]
  rw [e1] at tb
  refine ⟨?_, by omega, by omega⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The address the register of the LSE store holds, as `lseLoc` places it. -/
theorem lse_address (hp : Pre Q L m) {s f tok h : Nat} (hs : s < Q.splits)
    (hh : h < 12) (tn : f + tok < Q.nTok) :
    (Q.lseBase + sx (((f + (Q.nTok * s + tok)) * 12 + h) % 2^32) * 4) % 2^64 =
      (lseLoc Q s (f + tok) h).addr ∧ (lseLoc Q s (f + tok) h).addr < 2^64 ∧
      (lseLoc Q s (f + tok) h).addr % 4 = 0 := by
  have bd := output_word_small hp (h := h) (d := 127) hs (by simp only [heads]; omega)
    (by simp only [headDim]; omega) tn
  simp only [heads, headDim] at bd
  have rng := lseLoc_range (Q := Q) s (f + tok) h hs tn (by simp only [heads]; omega)
  have o := hp.lseRange
  have al := hp.lseAlign
  have e1 : (f + (Q.nTok * s + tok)) * 12 + h = (s * Q.nTok + (f + tok)) * 12 + h := by ring
  have tb : (f + (Q.nTok * s + tok)) * 12 + h < 2^31 := by rw [e1]; omega
  rw [Nat.mod_eq_of_lt (show (f + (Q.nTok * s + tok)) * 12 + h < 2^32 by omega), sx_small tb]
  simp only [lseLoc, heads] at rng ⊢
  rw [e1]
  rw [e1] at tb
  refine ⟨?_, by omega, by omega⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.StoreInject -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

private theorem split_token {n s K s' K' : Nat} (pos : 0 < n) (hK : K < n) (hK' : K' < n)
    (h : s * n + K = s' * n + K') : s = s' ∧ K = K' := by
  have h1 : (s * n + K) / n = s := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hK, Nat.add_zero]
  have h2 : (s' * n + K') / n = s' := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hK', Nat.add_zero]
  have hs : s = s' := by rw [← h1, ← h2, h]
  subst hs
  omega

/-- Two output elements at one location are one element. -/
theorem oLoc_inj {s K h c s' K' h' c' : Nat} (pos : 0 < Q.nTok) (hK : K < Q.nTok)
    (hK' : K' < Q.nTok) (hh : h < 12) (hh' : h' < 12) (hc : c < 128) (hc' : c' < 128)
    (e : oLoc Q s K h c = oLoc Q s' K' h' c') : s = s' ∧ K = K' ∧ h = h' ∧ c = c' := by
  have a := congrArg Loc.addr e
  simp only [oLoc, heads, headDim] at a
  have b : ((s * Q.nTok + K) * 12 + h) * 128 + c = ((s' * Q.nTok + K') * 12 + h') * 128 + c' := by
    omega
  have h1 : s * Q.nTok + K = s' * Q.nTok + K' := by omega
  obtain ⟨hs, hk⟩ := split_token pos hK hK' h1
  exact ⟨hs, hk, by omega, by omega⟩

/-- Two LSE elements at one location are one element. -/
theorem lseLoc_inj {s K h s' K' h' : Nat} (pos : 0 < Q.nTok) (hK : K < Q.nTok)
    (hK' : K' < Q.nTok) (hh : h < 12) (hh' : h' < 12)
    (e : lseLoc Q s K h = lseLoc Q s' K' h') : s = s' ∧ K = K' ∧ h = h' := by
  have a := congrArg Loc.addr e
  simp only [lseLoc, heads] at a
  have h1 : s * Q.nTok + K = s' * Q.nTok + K' := by omega
  obtain ⟨hs, hk⟩ := split_token pos hK hK' (by omega)
  exact ⟨hs, hk, by omega⟩

/-- The tokens of two requests meet only in one request. -/
theorem request_of_token (hp : Pre Q L m) {z z' a b : Nat} (hz : z < Q.b) (hz' : z' < Q.b)
    (ha : a < Q.qLen z) (hb : b < Q.qLen z') (e : Q.qStart z + a = Q.qStart z' + b) :
    z = z' ∧ a = b := by
  have key : ∀ {z z' a b : Nat}, z < z' → z' < Q.b → a < Q.qLen z →
      Q.qStart z + a = Q.qStart z' + b → False := by
    intro z z' a b lt hz' ha e
    have h1 := qStart_le hp (r := z) (by omega)
    have h2 := qStart_mono hp (r := z + 1) (r' := z') (by omega) hz'.le
    omega
  rcases Nat.lt_trichotomy z z' with lt | eq | gt
  · exact (key lt hz' ha e).elim
  · subst eq; exact ⟨rfl, by omega⟩
  · exact (key gt hz hb e.symm).elim

/-- The data-lane thread is fixed by its CTA coordinates, its row and its column half. -/
theorem thread_of_row (hp : Pre Q L m) {g g' : Nat} (hg : g < L.threads) (hg' : g' < L.threads)
    (lane : g % L.block < 128) (lane' : g' % L.block < 128)
    (hx : (L.ctaidOf (g / L.block)).get .x = (L.ctaidOf (g' / L.block)).get .x)
    (hy : (L.ctaidOf (g / L.block)).get .y = (L.ctaidOf (g' / L.block)).get .y)
    (hz : (L.ctaidOf (g / L.block)).get .z = (L.ctaidOf (g' / L.block)).get .z)
    (row : rowM (g % L.block) = rowM (g' % L.block))
    (bit : g % L.block / 16 % 2 = g' % L.block / 16 % 2) : g = g' := by
  have hc : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using hg)
  have hc' : g' / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using hg')
  rw [coordinates hp hc] at hx hy hz
  rw [coordinates hp hc'] at hx hy hz
  simp only [Dim3.get, kvHeads] at hx hy hz
  have rep : ∀ c : Nat, Q.b * (2 * (c / (2 * Q.b)) + c / Q.b % 2) + c % Q.b = c := by
    intro c
    have h1 := Nat.div_add_mod (c / Q.b) 2
    have h2 := Nat.div_add_mod c Q.b
    have h3 : c / Q.b / 2 = c / (2 * Q.b) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3] at h1
    rw [← h1] at h2
    exact h2
  have cta : g / L.block = g' / L.block := by
    rw [← rep (g / L.block), ← rep (g' / L.block), hx, hy, hz]
  have blk := hp.block
  have thr : g % L.block = g' % L.block := by
    unfold rowM at row
    omega
  have e1 := Nat.div_add_mod g L.block
  have e2 := Nat.div_add_mod g' L.block
  rw [cta, thr] at e1
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinHalf -/

section

-- domain: valid-rows
public section

/-! # The maximum of a block is the maximum of its two halves

The kernel's score of a key is `bias / scale + score` when the key is visible. The maximum of a
block of the fold (`blockMax`) is the maximum of these over the 128 columns of the block, which is
the larger of the maxima of the two halves of 64 columns the two lanes of a row work on. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX Finset SoftRow Classical

/-- **The kernel's score of a key**: `-inf` if the token does not see it. -/
@[expose] noncomputable def keyX (P : Params) (r tok h k : Nat) : EReal :=
  if k ≤ P.past r + tok then
    ((bias P r tok h k * (1 / P.scale) + score P r tok h k : ℝ) : EReal) else ⊥

/-- The score of column `c` of the block `s + i * splits`. -/
@[expose] noncomputable def colX (P : Params) (r s tok h i c : Nat) : EReal :=
  keyX P r tok h (128 * (P.splits * i + s) + c)

theorem sup_ite_bot (p : Nat → Prop) [DecidablePred p] (f : Nat → EReal) (s : Finset Nat) :
    s.sup (fun c => if p c then f c else ⊥) = (s.filter p).sup f := by
  rw [Finset.sup_ite]; simp

theorem foldr_sup (l : List Nat) (f : Nat → EReal) :
    l.foldr (fun k acc => max (f k) acc) ⊥ = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih]

/-- **The block's maximum is the maximum of the scores of its visible columns.** -/
theorem blockMax_eq {P : Params} {r s tok h d i : Nat} (hs : 0 < P.splits) (hsc : 0 < P.scale)
    (hi : i < P.numIters r s) :
    SoftFold.blockMax (kBlk P r s tok h d i) = (range 128).sup (colX P r s tok h i) := by
  have key : blockKeys P r s tok i =
      ((range 128).filter fun c => 128 * (P.splits * i + s) + c ≤ P.past r + tok).image
        (fun c => 128 * (P.splits * i + s) + c) := by
    have hb := blk_lt hs hi
    ext k
    unfold blockKeys keys
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    simp only [Params.inSplit, mem_filter, mem_range]
    have hm : P.splits * i = i * P.splits := Nat.mul_comm _ _
    constructor
    · rintro ⟨⟨-, -, hk⟩, hd⟩
      exact ⟨k - 128 * (P.splits * i + s), ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨c, ⟨hc, hv⟩, rfl⟩
      have hq : (128 * (P.splits * i + s) + c) / 128 = P.splits * i + s := by omega
      refine ⟨⟨by omega, ⟨by omega, ?_, by omega⟩, hv⟩, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      exact Nat.mul_mod_right _ _
  have e : SoftFold.blockMax (kBlk P r s tok h d i) =
      (blockKeys P r s tok i).sup fun k => (((pair P r tok h d k).1 / P.scale : ℝ) : EReal) := by
    unfold SoftFold.blockMax kBlk blockList
    rw [List.map_map, List.foldr_map]
    have := foldr_sup ((blockKeys P r s tok i).sort (· ≤ ·))
      fun k => (((pair P r tok h d k).1 / P.scale : ℝ) : EReal)
    rw [Finset.sort_toFinset] at this
    exact this
  rw [e, key, Finset.sup_image, ← sup_ite_bot]
  refine Finset.sup_congr rfl fun c _ => ?_
  unfold colX keyX pair
  dsimp only
  have hne := hsc.ne'
  have hb : ∀ a b : ℝ, (P.scale * a + b) / P.scale = b * (1 / P.scale) + a := fun a b => by
    field_simp
    ring
  split_ifs
  · simp only [Function.comp_apply, hb]
  · rfl

/-- The maximum of the scores of the 64 columns of half `hf` of a block. -/
@[expose] noncomputable def halfMax (P : Params) (r s tok h i hf : Nat) : EReal :=
  (range 64).sup fun c => colX P r s tok h i (64 * hf + c)

theorem sup128 (F : Nat → EReal) :
    (range 128).sup F = max ((range 64).sup F) ((range 64).sup fun c => F (64 + c)) := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => ?_
    by_cases h : c < 64
    · exact le_max_of_le_left (Finset.le_sup (f := F) (mem_range.2 h))
    · have h2 : c - 64 < 64 := by have := mem_range.1 hc; omega
      have h3 := Finset.le_sup (f := fun c => F (64 + c)) (mem_range.2 h2)
      rw [show 64 + (c - 64) = c by omega] at h3
      exact le_max_of_le_right h3
  · refine max_le (Finset.sup_le fun c hc => Finset.le_sup (mem_range.2 (by
      have := mem_range.1 hc; omega))) (Finset.sup_le fun c hc => Finset.le_sup (mem_range.2 (by
      have := mem_range.1 hc; omega)))

/-- **The block's maximum is the larger of its two halves'.** -/
theorem blockMax_halves {P : Params} {r s tok h d i : Nat} (hs : 0 < P.splits)
    (hsc : 0 < P.scale) (hi : i < P.numIters r s) :
    SoftFold.blockMax (kBlk P r s tok h d i) =
      max (halfMax P r s tok h i 0) (halfMax P r s tok h i 1) := by
  rw [blockMax_eq hs hsc hi, sup128]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end
