-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Lemmas.V5.Core.Values
import Lemmas.V5.Core.Tmpl
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.FlashKdaFwd.Proof.Cert.Paths0
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Step.Combinators
import Kernels.FlashKdaFwd.Proof.Cert.Regs
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
import Kernels.FlashKdaFwd.Proof.Ref.StartupStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.CarryStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.ProducerStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.ProducerLoopStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.ComputeStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.ComputeLoopStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.StoreStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.EpilogueStepsV5
import Kernels.FlashKdaFwd.Proof.Ref.CarryLoadV5
import Kernels.FlashKdaFwd.Proof.Ref.ComputeV5
import Kernels.FlashKdaFwd.Proof.Ref.ConversionV5
import Kernels.FlashKdaFwd.Proof.Ref.EpilogueV5
import Kernels.FlashKdaFwd.Proof.Ref.ProducerV5
import Kernels.FlashKdaFwd.Proof.Ref.TrapV5
import Kernels.FlashKdaFwd.Proof.Ref.SynchronizationV5

/-! # Thread machine soundness and reference proof helpers -/

section

public section

/-! # The literal names of the parameter objects 1 to 9 are the specification's names

The thread machine names a parameter by the literal the decoded code carries (`paramName i`,
`Proof/Thread/ParamNames.lean`); the specification's precondition names it `param "i"`, the
kernel's name followed by `_param_i`. `Proof/Thread/ParamBridge.lean` has the equations the
machine itself needs (the objects 0 and 10 and the scalars). The reference layer needs the
remaining by-value objects to read a tensor map off `Pre`: the objects 1 to 7 hold the maps of
the tile loads (`beta` and the six workspace arrays), 8 the map of the initial state and 9 the
map of the final state.

Each equation is one kernel evaluation of a 1,425-character string (about a minute and several
gigabytes; the elaborator cannot do it). Import this file only where a tensor-map descriptor is
derived: the generic lemmas (`Ref/TensorLoad.lean`) take the name equation as a hypothesis. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

theorem paramName_1 : paramName 1 = param "1" := by kernel_rfl
theorem paramName_2 : paramName 2 = param "2" := by kernel_rfl
theorem paramName_3 : paramName 3 = param "3" := by kernel_rfl
theorem paramName_4 : paramName 4 = param "4" := by kernel_rfl
theorem paramName_5 : paramName 5 = param "5" := by kernel_rfl
theorem paramName_6 : paramName 6 = param "6" := by kernel_rfl
theorem paramName_7 : paramName 7 = param "7" := by kernel_rfl
theorem paramName_8 : paramName 8 = param "8" := by kernel_rfl
theorem paramName_9 : paramName 9 = param "9" := by kernel_rfl

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # Tools of the reference layer

The reference layer proves, phase by phase, an invariant of the states of a thread's machine
and reads facts about the thread's events off it. This file has what every phase uses; nothing
in it names a site.

* `Returned P X g`: what a thread's invariant has to know about the values its events return.
  An invariant that says where a thread is needs three facts from the layers above: an
  election over the full warp elects lane 0 (the assumption `electZero`; `returned_elect`), a
  shuffle of the warp index returns the warp index (every lane of a warp sends the same number;
  a source fact, a hypothesis here), and a load of an entry of the offsets array returns the
  launch content (the assumption `inputReadOnly` with `Pre.offsets`; `returned_offs`). The
  first and the third are proved here from consistency alone, without any machine: the
  tracking theorem of the thread layer rests on the third.
* `phase_inv`: the induction along a thread's states for one phase. An invariant `I k s` of
  the trace position and the state holds before every event of the thread until the phase's
  exit condition `E` held at an earlier position. Each step gets the concrete state, the
  instruction and the firing fact of the event (from the machine's soundness), and that the
  event is not undefined behaviour (an undefined-behaviour event is a thread's last, and the
  invariant is only claimed before an event). It does not use tracking (`Frame.Tracked`).
* `loadWord_some`, `loadWord_ne`, `elNext_some`, `elNextB_some`, `shNext_some`,
  `wtNext_some`: what a successor of one of the forms of `nextR_<site>` says about the event
  and the successor state.
* `reg_w`, `reg_p`: the value a concrete state holds in a register, from the
  machine's facts.
* `count_snoc`: one more event in a counted prefix.
* `file_simp`: the simp set that reads a rewritten register file at literal registers.
* `finVal`, `getLit`: simprocs that evaluate a closed `Fin` numeral's value and an entry of a
  closed table of numbers, so that a statement indexed by a position's ordinal reduces at a
  literal position.
* `ref_site [lemmas]`, `ref_facts [lemmas]`: the two phase-independent parts of a step's proof
  (the successor's site; a conjunction of register facts of the successor). A phase wraps
  `ref_facts` with the names of its own predicates (`Startup/Steps.lean`: `ref_pos`).
* `phase_event`: an event at a followed state, with the phase invariant or "the thread left
  the phase", and the concrete state and firing fact of the event. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### What the events of a thread return -/

/-- **The returned values an invariant of thread `g` relies on.** -/
structure Returned (P : Params) (X : Execution) (g : Nat) : Prop where
  /-- An election over the full warp elected lane 0. -/
  elect : ∀ {k pc inst ld : Nat}, X.get (g, k) = some ⟨pc, .elect 4294967295 inst ld⟩ → ld = 0
  /-- A shuffle returned a value whose word is the thread's warp index. -/
  shfl : ∀ {k pc b c : Nat} {md : ShflMode} {a v : Value} {ok : Bool},
    X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩ → wordOf v = some (warp g)
  /-- A load, at one of the 21 load instructions of the offsets array, of the eight bytes of
  entry `i` returned the entry. -/
  offs : ∀ {k pc i : Nat} {bs : List (Option Byte)}, i ≤ P.sequences →
    Assumptions.inputReadSites.contains pc = true → bs.length = 8 →
    X.get (g, k) = some ⟨pc, .rd { loc := P.offsetLoc i, size := 8 } bs⟩ →
      rebuild 3 bs = .ok (.bits 64 (W (firstToken P.length i)))

/-- The election field holds in every consistent execution (assumption `electZero`). -/
theorem returned_elect {K : Kernel} (hX : Consistent L K Assumptions.all mem0 X)
    {k pc inst ld : Nat} (h : X.get (g, k) = some ⟨pc, .elect 4294967295 inst ld⟩) : ld = 0 :=
  hX.asm Assumptions.electZero (by simp [Assumptions.all]) (g, k) pc inst ld h

/-- The name of parameter 15 in the assumption `inputReadOnly` is the specification's. -/
theorem offsetsParam_eq : Assumptions.offsetsParam = param "15" := by
  show Decoded.kernel.name ++ "_param_15" = Decoded.kernel.name ++ "_param_" ++ "15"
  rw [String.append_assoc]
  rfl

/-- Eight bytes that are the bytes of a 64-bit integer rebuild to it. -/
theorem rebuild_bits64 {bs : List (Option Byte)} {x : BitVec 64} (hl : bs.length = 8)
    (h : ∀ k < 8, bs[k]? = some (some ((Value.bits 64 x).byteAt k))) :
    rebuild 3 bs = .ok (.bits 64 x) := by
  have hb : bs = (Value.bits 64 x).toBytes.map some := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 8
    · rw [h k hk]
      simp [Value.toBytes, Value.bytes, hk]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
        simp [Value.toBytes, Value.bytes]; omega)]
  rw [hb]
  exact V5.Core.rebuild_scalar (by simp [Value.bytes]) rfl

/-- **The offsets field holds in every consistent execution** under the precondition: the
assumption `inputReadOnly` says the eight bytes read are the launch bytes, and `Pre.offsets`
says the launch bytes of entry `i` are those of the integer `firstToken P.length i`. -/
theorem returned_offs {K : Kernel} (hpre : Pre P L mem0)
    (hX : Consistent L K Assumptions.all mem0 X) {e : EvId} {pc i : Nat}
    {bs : List (Option Byte)} (hi : i ≤ P.sequences)
    (hpc : Assumptions.inputReadSites.contains pc = true) (hl : bs.length = 8)
    (he : X.get e = some ⟨pc, .rd { loc := P.offsetLoc i, size := 8 } bs⟩) :
    rebuild 3 bs = .ok (.bits 64 (W (firstToken P.length i))) := by
  have hwf := hX.asm Assumptions.inputReadOnly (by simp [Assumptions.all]) e pc _ bs he hpc
  refine rebuild_bits64 hl fun k hk => ?_
  refine hwf k hk ⟨rfl, rfl, BitVec.ofNat 64 P.offsetsBase, ?_, ?_, ?_⟩ _ (hpre.offsets i hi k hk)
  · rw [offsetsParam_eq]; exact hpre.paramOffsets
  · have := offsets_lt hpre
    simp only [Params.offsetLoc, Loc.at, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have := offsets_lt hpre
    simp only [Params.offsetLoc, Loc.at, BitVec.toNat_ofNat, hpre.gridShape]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- No event of a thread follows its undefined-behaviour event. -/
theorem le_ub_index {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L K A mem0 X) {j k pc : Nat} {f : Fault} {e : Event}
    (hj : X.get (g, j) = some ⟨pc, .ub f⟩) (he : X.get (g, k) = some e) : k ≤ j := by
  obtain ⟨o, hr⟩ := hX.thr g (V5.Frame.lt_of_get hX he)
  have hlast := V5.run_end_last hr hj (.inl ⟨f, rfl⟩)
  have hk := (List.getElem?_eq_some_iff.mp he).1
  change k < (X.tr g).length at hk
  omega

/-! ### The induction of one phase -/

/-- **A phase invariant along a thread's states.** -/
theorem phase_inv {K : Kernel} {A : List Assumption} {C : (g : Nat) → Flow.Code K A L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (I E : Nat → (C g).D → Prop) (h0 : I 0 (C g).init)
    (hs : ∀ (k : Nat) (e : Event) (s s' : (C g).D) (t : TState) (ins : Instr)
      (o : Option TState), X.get (g, k) = some e → Frame.stateAt C X g k = some (some s) →
      I k s → (C g).AtD s t → K.code[(C g).pc s]? = some ins →
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o → (∀ pc f, e ≠ ⟨pc, .ub f⟩) →
      (C g).next s e = some (some s') → I (k + 1) s' ∨ E (k + 1) s') :
    ∀ k s, k < (X.tr g).length → Frame.stateAt C X g k = some (some s) →
      I k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt C X g j = some (some s0) ∧ E j s0 := by
  have key := Frame.stateAt_inv (C := C) (X := X) (g := g)
    (fun k s => k < (X.tr g).length →
      I k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt C X g j = some (some s0) ∧ E j s0)
    (fun _ => .inl h0) (by
      intro k e s s' he hσ hI hn hk1
      have hk : k < (X.tr g).length := by omega
      rcases hI hk with hI | ⟨j, hj, s0, h1, h2⟩
      · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
        have hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
          rintro pc f rfl
          obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k + 1]? = some e' :=
            ⟨_, List.getElem?_eq_getElem hk1⟩
          have := Ref.le_ub_index hX he he'
          omega
        rcases hs k e s s' t ins o he hσ hI hat hc hf hub hn with h | h
        · exact .inl h
        · have hσ' : Frame.stateAt C X g (k + 1) = some (some s') := by
            rw [Frame.stateAt_succ he, hσ]
            exact hn
          exact .inr ⟨k + 1, le_rfl, s', hσ', h⟩
      · exact .inr ⟨j, by omega, s0, h1, h2⟩)
  intro k s hk hσ
  exact key k s (by omega) hσ hk

/-- **An event of a phase**: the state before an event of a launched thread satisfies the
phase invariant, with the concrete state and the firing fact of the event, or the thread left
the phase (`hinv` is the phase's theorem, e.g. `startup_inv`). -/
theorem phase_event {K : Kernel} {A : List Assumption} {C : (g : Nat) → Flow.Code K A L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    {I : Nat → (C g).D → Prop} {Past : Nat → Prop}
    (hinv : ∀ k s, k < (X.tr g).length → Frame.stateAt C X g k = some (some s) → I k s ∨ Past k)
    {k : Nat} {s : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt C X g k = some (some s)) :
    (I k s ∧ ∃ t ins o, (C g).AtD s t ∧ K.code[(C g).pc s]? = some ins ∧
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o) ∨ Past k := by
  rcases hinv k s (List.getElem?_eq_some_iff.mp he).1 hσ with h | h
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
    exact .inl ⟨h, t, ins, o, hat, hc, hf⟩
  · exact .inr h

/-! ### The five forms of a successor -/

/-- The successor after an election: the elected lane goes to `f ld true`, the others to
`f ld false`. -/
@[expose]
def elNext (L : Launch) (g : Nat) (e : Event) (f : Nat → Bool → D) : Option (Option D) :=
  match e.kind with
  | .elect _ _ ld => some (some (if laneOf L g = ld then f ld true else f ld false))
  | _ => none

/-- The successor after an election, with "this lane is the elected one" as a Boolean. -/
@[expose]
def elNextB (L : Launch) (g : Nat) (e : Event) (f : Nat → Bool → D) : Option (Option D) :=
  match e.kind with
  | .elect _ _ ld => some (some (f ld (laneOf L g == ld)))
  | _ => none

/-- The successor after a shuffle whose received value is read as an integer. -/
@[expose]
def shNext (e : Event) (f : BitVec 64 → Bool → D) : Option (Option D) :=
  match e.kind with
  | .shfl _ _ _ _ v ok =>
    match wordOf v with
    | some n => some (some (f (BitVec.ofNat 64 n) ok))
    | none => none
  | _ => none

/-- The successor after a poll of an mbarrier. -/
@[expose]
def wtNext (e : Event) (f : Bool → D) : Option (Option D) :=
  match e.kind with
  | .wait _ _ ok _ _ => some (some (f ok))
  | _ => none

variable {e : Event} {d' : D}

theorem loadWord_some {f : BitVec 64 → D} (h : loadWord e f = some (some d')) :
    ∃ a bs x, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 64 x) ∧ d' = f x := by
  unfold loadWord at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i v hv
      unfold onWord64 at h
      split at h
      · rename_i y
        exact ⟨a, bs, y, hk, hv, (Option.some.inj (Option.some.inj h)).symm⟩
      · cases h
    · cases h
  · cases h

/-- **The give-up of the machine**: a load of the offsets array whose bytes rebuild to a
64-bit integer is followed. -/
theorem loadWord_ne {f : BitVec 64 → D} {a : Acc} {bs : List (Option Byte)} {y : BitVec 64}
    (hk : e.kind = .rd a bs) (hy : rebuild 3 bs = .ok (.bits 64 y)) :
    loadWord e f ≠ some none := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  rw [loadWord_rd hy, onWord64_bits]
  intro h
  cases h

theorem elNext_some {f : Nat → Bool → D} (h : elNext L g e f = some (some d')) :
    ∃ mask inst ld, e.kind = .elect mask inst ld ∧
      d' = f ld (decide (laneOf L g = ld)) := by
  unfold elNext at h
  split at h
  · rename_i mask inst ld hk
    refine ⟨mask, inst, ld, hk, ?_⟩
    have := Option.some.inj (Option.some.inj h)
    by_cases hl : laneOf L g = ld <;> simp [hl] at this ⊢ <;> exact this.symm
  · cases h

theorem elNextB_some {f : Nat → Bool → D} (h : elNextB L g e f = some (some d')) :
    ∃ mask inst ld, e.kind = .elect mask inst ld ∧ d' = f ld (laneOf L g == ld) := by
  unfold elNextB at h
  split at h
  · rename_i mask inst ld hk
    exact ⟨mask, inst, ld, hk, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

theorem shNext_some {f : BitVec 64 → Bool → D} (h : shNext e f = some (some d')) :
    ∃ md a b c v ok n, e.kind = .shfl md a b c v ok ∧ wordOf v = some n ∧
      d' = f (BitVec.ofNat 64 n) ok := by
  unfold shNext at h
  split at h
  · rename_i md a b c v ok hk
    split at h
    · rename_i n hn
      exact ⟨md, a, b, c, v, ok, n, hk, hn, (Option.some.inj (Option.some.inj h)).symm⟩
    · cases h
  · cases h

theorem wtNext_some {f : Bool → D} (h : wtNext e f = some (some d')) :
    ∃ m q ok acq sc, e.kind = .wait m q ok acq sc ∧ d' = f ok := by
  unfold wtNext at h
  split at h
  · rename_i m q ok acq sc hk
    exact ⟨m, q, ok, acq, sc, hk, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

theorem elNext_ne {f : Nat → Bool → D} : elNext L g e f ≠ some none := by
  unfold elNext
  split <;> (intro h; cases h)

theorem elNextB_ne {f : Nat → Bool → D} : elNextB L g e f ≠ some none := by
  unfold elNextB
  split <;> (intro h; cases h)

theorem shNext_ne {f : BitVec 64 → Bool → D} : shNext e f ≠ some none := by
  unfold shNext
  repeat' split
  all_goals (intro h; cases h)

theorem wtNext_ne {f : Bool → D} : wtNext e f ≠ some none := by
  unfold wtNext
  split <;> (intro h; cases h)

/-! ### Registers of a concrete state -/

/-- The concrete register file agrees with the abstract file on live registers. -/
theorem liveReg {d : D} {t : TState} (hat : (code L g).AtD d t) {r : Nat}
    (hr : r ∈ Ref.live d.site.pc) : t.regs r = some (valueOf d r) :=
  holds_mem hat.2.2.2.2 (mem_factsFrom hr)

/-- An integer register that is live at a state's site holds the file's word. -/
theorem reg_w {d : D} {t : TState} (hat : (code L g).AtD d t) {r : Nat}
    (hr : r ∈ Ref.live d.site.pc) {n : Nat} (hk : kind r = .word n) :
    t.regs r = some (.bits n (d.w r)) := by
  rw [liveReg hat hr]
  simp only [valueOf, hk]

/-- A predicate register that is live at a state's site holds the file's Boolean. -/
theorem reg_p {d : D} {t : TState} (hat : (code L g).AtD d t) {r : Nat}
    (hr : r ∈ Ref.live d.site.pc) (hk : kind r = .pred) : t.regs r = some (.pred (d.p r)) := by
  rw [liveReg hat hr]
  simp only [valueOf, hk]

/-! ### Event shapes -/

/-- A load either reads the selected element or faults on misalignment. -/
theorem loadEvent {t : TState} {pc : Nat} {e : Event} {o : Option TState}
    {sp : Space} {w : Nat} {ds : List Nat} {base j : Nat} {off : Int} {loc : Loc}
    {P : Event → Prop}
    (hf : Fires pc (loadTmpl Assumptions.all L g t sp false w ds base off) e o)
    (hea : effAddr L g t sp base off = .ok loc) (hs : t.sub = j)
    (hrd : ∀ bs : List (Option Byte), bs.length = w / 8 →
      P ⟨pc, .rd { loc := loc.at (w / 8 * j), size := w / 8, elem := j } bs⟩)
    (hub : w / 8 = 0 ∨ loc.addr % (w / 8 * ds.length) ≠ 0 → P ⟨pc, .ub .misaligned⟩) :
    P e := by
  simp only [loadTmpl, hea, hs, elemAcc, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf with hm
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    obtain ⟨rfl, -⟩ := hf
    exact hub hm
  · simp only [pure, Except.pure, Fires] at hf
    obtain ⟨bs, hl, rfl, -⟩ := hf
    exact hrd bs hl

private theorem noMbarWiden (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

/-- FlashKDA's polls retain the instruction's acquire flag and scope. -/
theorem waitEvent {t : TState} {pc p base : Nat} {par : Opnd} {off : Int} {acq : Bool}
    {sc : MbarScope} {e : Event} {o : Option TState} {m : Loc} {q : BitVec 64}
    {P : Event → Prop}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) e o)
    (hq : readBits L g t 32 par = .ok q) (hm : mbarLoc L g t base off = .ok m)
    (hP : ∀ ok, P ⟨pc, .wait m (q.toNat % 2) ok acq sc⟩) : P e := by
  simp only [eventTmpl, V5.Core.widenMbarScope_eq_self (noMbarWiden _), tmaTmpl, hm, hq,
    bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
  obtain ⟨ok, rfl, -⟩ := hf
  exact hP ok

/-- FlashKDA's CTA arrivals retain the instruction's release flag and scope. -/
theorem arriveEvent {t : TState} {pc base : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {e : Event} {o : Option TState} {m : Loc}
    {b n : BitVec 64} {P : Event → Prop}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarArrive base off tx count false
      rel sc st)) e o)
    (hb : readBits L g t 32 tx = .ok b) (hn : readBits L g t 32 count = .ok n)
    (hm : mbarLoc L g t base off = .ok m) (hP : P ⟨pc, .arrive m b.toNat n.toNat rel sc⟩) :
    P e := by
  simp only [eventTmpl, V5.Core.widenMbarScope_eq_self (noMbarWiden _), tmaTmpl,
    Bool.false_eq_true, ↓reduceIte, hm, hb, hn, bind, Except.bind, pure, Except.pure,
    ofExec, Fires] at hf
  obtain ⟨rfl, -⟩ := hf
  exact hP

/-! ### Counting along a trace -/

/-- One more event in a counted prefix. -/
theorem count_snoc (c : Event → Bool) {k : Nat} (he : X.get (g, k) = some e) :
    ((X.tr g).take (k + 1)).countP c = ((X.tr g).take k).countP c + (if c e = true then 1 else 0) :=
  Frame.countP_take_succ_ite c he

/-- An event that is not a barrier arrival is no `bar.sync 0`. -/
theorem isBarId_of_kind {id : Nat} (h : ∀ i c m, e.kind ≠ .bar i c m) :
    Execution.isBarId id e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> first | rfl | exact absurd rfl (h _ _ _)

/-- `file_simp [lemmas] at loc`: read rewritten register files at literal registers, with the
transition functions and the facts given as `lemmas`. -/
syntax "file_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| file_simp $[$loc]?) => `(tactic| file_simp [] $[$loc]?)
  | `(tactic| file_simp [$ls,*] $[$loc]?) => `(tactic|
      simp only [PTX.Kernels.FlashKdaFwd.Proof.Thread.setW_apply,
        PTX.Kernels.FlashKdaFwd.Proof.Thread.setP_apply,
        PTX.Kernels.FlashKdaFwd.Proof.Thread.valueEx_apply, lookupLit, Option.getD_some,
        Option.getD_none, $ls,*] $[$loc]?)

open Lean Meta Simp in
/-- `finVal`: the value of a closed `Fin` numeral (`((3 : Fin 11) : Nat)` is `3`), so that a
table indexed by a position's ordinal reduces at a literal position. -/
dsimproc_decl finVal (Fin.val _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let r ← whnfD e
  let some n ← (Meta.evalNat r).run | return .continue
  return .done (mkNatLit n)

open Lean Meta Simp in
/-- `getLit`: an entry of a closed table of numbers (`[498, 501].getD 1 0` is `501`). -/
dsimproc_decl getLit (List.getD _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let r ← whnfD e
  let some n ← (Meta.evalNat r).run | return .continue
  return .done (mkNatLit n)

/-- `ref_site [lemmas]`: the site of the successor state (`lemmas`: the transition function
and the decided branch conditions). -/
syntax "ref_site" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ref_site [$ls,*]) => `(tactic| (first
      | rfl
      | (file_simp [Bool.false_eq_true, ↓reduceIte, $ls,*]; done)
      | (file_simp [Bool.false_eq_true, ↓reduceIte, $ls,*]; rfl)))

/-- `ref_facts [lemmas]`: a conjunction of register facts of the successor state: unfold and
read the file (`lemmas`: the phase's predicates, the transition function, the decided branch
conditions, the facts of the old position, the closed forms), then normalize the 32-bit
arithmetic on words with the bounds in context (`word_norm`). -/
syntax "ref_facts" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ref_facts [$ls,*]) => `(tactic| (
      (try file_simp [PTX.Kernels.FlashKdaFwd.Proof.Ref.finVal,
        PTX.Kernels.FlashKdaFwd.Proof.Ref.getLit, Bool.false_eq_true, ↓reduceIte, and_self,
        and_true, true_and, $ls,*]) <;>
      (try word_norm) <;> (try simp only [and_self, and_true, true_and])))

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # The entry of the thread machine, and its launch facts

From a thread's first state, local steps reach its first site with the file `init` states
(`start`). The launch facts the machine needs (`Launched`: the scalar parameters the code loads
and two fields of by-value parameter objects) follow from the specification's precondition
(`Launched.of_pre`), so the step obligations and the entry need the precondition only. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {L : Launch} {g : Nat}

/-- A field of four bytes the launch gives as an integer is supplied. -/
theorem supplied_of_intBytes {x : Nat} {p : String} (h : intBytes x 128 p L) :
    V5.Core.ParamSupplied L p 128 (32 / 8) :=
  fun k hk => ⟨_, h k hk⟩

/-- **The launch facts of the thread machine hold under the specification's precondition.** -/
theorem Launched.of_pre {P : Params} {mem0 : Mem0} (h : Pre P L mem0) : Launched L where
  param := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [paramName_11]; exact h.paramOutput⟩
    · exact ⟨_, by rw [paramName_12]; exact h.paramTokens⟩
    · exact ⟨_, by rw [paramName_13]; exact h.paramHeads⟩
    · exact ⟨_, by rw [paramName_15]; exact h.paramOffsets⟩
    · exact ⟨_, by rw [paramName_16]; exact h.paramTiles⟩
  obj := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, by rw [paramName_0]; exact h.object0, by decide, by decide⟩
    · exact ⟨_, _, by rw [paramName_10]; exact h.object10, by decide, by decide⟩
  bytes := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rw [paramName_0]; exact supplied_of_intBytes h.scaleV
    · rw [paramName_10]; exact supplied_of_intBytes h.scaleOut

/-- A thread's first site is a first event: sub-step 0. -/
theorem init_sub (L : Launch) (g : Nat) : (init L g).site.sub = 0 := by
  simp only [init, entry]
  split_ifs <;> rfl

/-- A thread's first site is a first event: an empty accumulator. -/
theorem init_acc (L : Launch) (g : Nat) : (init L g).site.acc = [] := by
  simp only [init, entry]
  split_ifs <;> rfl

section EntryPath
open PTX.Flow.Arith32 PTX.V5.Cert

set_option maxRecDepth 100000

private def beforeRole (L : Launch) (R : Nat → Option Value) : Nat → Option Value :=
  toRegsOver [(2262, .bits 64 (r64 (paramBits L 15)))] R

private def atRole (L : Launch) (g : Nat) (R : Nat → Option Value) : Nat → Option Value :=
  let tid := sreg ((L.tidOf g).get .x)
  toRegsOver [(5, .pred (scmpi .lt .u tid 160)), (4, .pred (scmpi .lt .u tid 128)),
    (308, .bits 32 (shru tid 5)), (307, .bits 32 tid),
    (2247, .bits 64 (r64 (r64 (paramBits L 15))))] (beforeRole L R)

private theorem roleSetup (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool) :
    execPath Assumptions.all L g ((Paths0.path_entry_0.drop 12).take 5)
      ⟨12, beforeRole L R, cf, 0, [], none⟩ = some ⟨17, atRole L g R, cf, 0, [], none⟩ := by
  change some _ = some _
  congr 1
  simp only [PTX.next, setReg, atRole]
  congr 1
  funext r
  simp only [toRegsOver_cons, toRegsOver_nil, Function.update, beq_iff_eq]
  have hs : ¬ (truncBits 32 (BitVec.ofInt 64 5)).toNat ≥ 32 := by decide
  simp only [DType.width, DType.kind?, scmpi, shru, i32, r32, r64,
    V5.Core.truncBits_idem, hs, ↓reduceIte]
  split_ifs <;> subst_vars <;> rfl

private def rolePath (compute load : Bool) : List (Nat × Instr) :=
  Paths0.path_entry_0.drop 17 ++ if compute then Paths0.path_entry_4
    else Paths0.path_entry_1 ++ if load then Paths0.path_entry_2 else []

private def roleInputs (compute load : Bool) (R : Nat → Option Value) : Nat → Option Value :=
  toRegsOver [(5, .pred load), (4, .pred compute)] R

private def roleEnd (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (compute load : Bool) : TState :=
  (execPath Assumptions.all L g (rolePath compute load)
    ⟨17, roleInputs compute load R, cf, 0, [], none⟩).getD {}

private theorem roleExec (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (compute load : Bool) :
    execPath Assumptions.all L g (rolePath compute load)
      ⟨17, roleInputs compute load R, cf, 0, [], none⟩ =
      some (roleEnd L g R cf compute load) := by
  cases compute <;> cases load <;> rfl

private theorem roleFacts (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (hR : PTX.Proof.Holds R (factsAt 11 (init L g))) :
    let tid := sreg ((L.tidOf g).get .x)
    let c := scmpi .lt .u tid 128
    let a := scmpi .lt .u tid 160
    V5.Cert.At (roleEnd L g (atRole L g R) cf c a) (init L g).site.pc (facts (init L g)) := by
  dsimp only
  cases hc : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 <;>
    cases ha : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160
  all_goals
    simp only [init, entry, hc, ha, sel, Bool.false_eq_true, ↓reduceIte]
    simp only [scmpi_eq_setp, cmpLit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, hR⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR⟩

private theorem roleLoad {L : Launch} {g : Nat} (hL : Launched L) (R : Nat → Option Value)
    (cf : Option Bool) :
    execPath Assumptions.all L g ((Paths0.path_entry_0.drop 11).take 1)
      ⟨11, R, cf, 0, [], none⟩ = some ⟨12, beforeRole L R, cf, 0, [], none⟩ := by
  refine execPath_step (t1 := ⟨12, beforeRole L R, cf, 0, [], none⟩) rfl ?_ rfl
  refine execInstr_unguarded rfl rfl ?_
  change (match L.params (paramName 15) with
    | some v => Except.ok (PTX.next (setReg ⟨11, R, cf, 0, [], none⟩ 2262 (.bits 64 (r64 v))))
    | none => Except.error Fault.badParam) = Except.ok ⟨12, beforeRole L R, cf, 0, [], none⟩
  rw [hL.p15]
  change Except.ok (PTX.next (setReg ⟨11, R, cf, 0, [], none⟩ 2262
    (.bits 64 (r64 (paramBits L 15))))) = Except.ok ⟨12, beforeRole L R, cf, 0, [], none⟩
  rw [setReg_over]
  rfl

private theorem entrySliceCode (offset len : Nat) :
    checkCodeTable kernel ((Paths0.path_entry_0.drop offset).take len) := by
  have h := congrArg (fun entries => (entries.drop offset).take len) Paths0.path_entry_0_ok
  simpa only [checkCodeTable, List.map_take, List.map_drop] using h

private theorem roleCode (c a : Bool) : checkCodeTable kernel (rolePath c a) := by
  have h₀ : checkCodeTable kernel (Paths0.path_entry_0.drop 17) := by
    have h := congrArg (List.drop 17) Paths0.path_entry_0_ok
    simpa only [checkCodeTable, List.map_drop] using h
  apply V5.Step.checkCodeTable_append h₀
  cases c
  · cases a
    · exact Paths0.path_entry_1_ok
    · exact V5.Step.checkCodeTable_append Paths0.path_entry_1_ok Paths0.path_entry_2_ok
  · exact Paths0.path_entry_4_ok

private theorem startV5 {L : Launch} {g : Nat} (hL : Launched L) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      V5.Cert.At t (init L g).site.pc (facts (init L g)) := by
  let path := Paths0.path_entry_0.take 11
  let t := (execPath Assumptions.all L g path {}).getD {}
  have he : execPath Assumptions.all L g path {} = some t := by kernel_rfl
  have ht : V5.Cert.At t 11 (factsAt 11 (init L g)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (repeat' first | rfl | constructor)
  have hstart := V5.Core.run_rtg (runPath_generic (entrySliceCode 0 11) he)
  have hload := roleLoad (g := g) hL t.regs t.cf
  have ht11 : t = ⟨11, t.regs, t.cf, 0, [], none⟩ := rfl
  rw [← ht11] at hload
  have hprefix := V5.Core.run_rtg (runPath_generic (entrySliceCode 11 1) hload)
  have hsetup := V5.Core.run_rtg (runPath_generic (entrySliceCode 12 5)
    (roleSetup L g t.regs t.cf))
  let tid := sreg ((L.tidOf g).get .x)
  let c := scmpi .lt .u tid 128
  let a := scmpi .lt .u tid 160
  let R := atRole L g t.regs
  have hrole := roleExec L g R t.cf c a
  have hi : roleInputs c a R = R := toRegsOver_eq_of_holds ⟨rfl, rfl, trivial⟩
  rw [hi] at hrole
  have hlast := V5.Core.run_rtg (runPath_generic (roleCode c a) hrole)
  exact ⟨_, ((hstart.trans hprefix).trans hsetup).trans hlast,
    roleFacts L g t.regs t.cf ht.2.2.2.2⟩

end EntryPath

set_option maxRecDepth 100000 in
/-- The entry loads the parameters, then follows the certified path for the thread's role. -/
theorem start (hL : Launched L) (_hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (code L g).AtD (code L g).init t ∧ (code L g).inv (code L g).init := by
  obtain ⟨t, hr, ht⟩ := startV5 (g := g) hL
  have holds (F : List (Nat × Value)) (h : V5.Cert.Holds t.regs F) : Holds t.regs F := by
    induction F with
    | nil => trivial
    | cons _ _ ih => exact ⟨h.1, ih h.2⟩
  refine ⟨t, hr, ⟨ht.1, ht.2.1.trans (init_sub L g).symm, ht.2.2.1.trans (init_acc L g).symm,
    ht.2.2.2.1, ?_⟩, trivial⟩
  change Holds t.regs (facts (init L g))
  exact holds _ ht.2.2.2.2

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # The successor of the thread machine at the sites of the startup phase, by form

The generated machine (`Thread/Next.lean`) states the successor at each site with its own
`match` on the event. The reference layer reads a successor through five named forms, so that
one lemma per form says what a successor means for the event and the next state:

* a plain successor `some (some d')`, whatever the event (initializations, fences, barriers,
  arrivals, tensor copies);
* `loadWord` (the generator's own, `Thread/EventLib.lean`): a load of the offsets array; bytes
  that rebuild to no value stop the thread, a 64-bit integer continues with the word, any
  other value is the machine's only give-up (excluded by the assumption `inputReadOnly`);
* `elNext` and `elNextB`: an election; the successor depends on the elected lane and on
  whether the thread's lane is the elected one (stated with `if` at the first four elections
  and with a Boolean at the fifth, as the generator writes them);
* `shNext`: a shuffle whose received value the code reads as an integer;
* `wtNext`: a poll of an mbarrier.

`nextR_<site>` is the equation of each of the 64 sites of the phase in its form, by `rfl` from
the generated definition. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

variable {L : Launch} {g : Nat} (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
  (e : Event)


theorem nextR_elect_0 : Thread.next L g ⟨.elect 0, w, p, x⟩ e =
    elNext L g e fun ld b =>
      after_elect_0 L g (scope_elect_0 ⟨.elect 0, w, p, x⟩ ld b) := by rfl

theorem nextR_elect_1 : Thread.next L g ⟨.elect 1, w, p, x⟩ e =
    elNext L g e fun ld b =>
      after_elect_1 L g (scope_elect_1 ⟨.elect 1, w, p, x⟩ ld b) := by rfl

theorem nextR_elect_2 : Thread.next L g ⟨.elect 2, w, p, x⟩ e =
    elNext L g e fun ld b =>
      after_elect_2 L g (scope_elect_2 ⟨.elect 2, w, p, x⟩ ld b) := by rfl

theorem nextR_elect_3 : Thread.next L g ⟨.elect 3, w, p, x⟩ e =
    elNext L g e fun ld b =>
      after_elect_3 L g (scope_elect_3 ⟨.elect 3, w, p, x⟩ ld b) := by rfl

theorem nextR_elect_4 : Thread.next L g ⟨.elect 4, w, p, x⟩ e =
    elNextB L g e fun ld b =>
      after_elect_4 L g (scope_elect_4 ⟨.elect 4, w, p, x⟩ ld b) := by rfl

theorem nextR_shfl_0 : Thread.next L g ⟨.shfl 0, w, p, x⟩ e =
    (match e.kind with
    | .shfl _ _ _ _ _ ok => some (some (after_shfl_0 L g ⟨.shfl 0, w, p, x⟩ 0 ok))
    | _ => none) := by rfl

theorem nextR_shfl_1 : Thread.next L g ⟨.shfl 1, w, p, x⟩ e =
    shNext e fun n ok => after_shfl_1 L g ⟨.shfl 1, w, p, x⟩ n ok := by rfl

theorem nextR_shfl_2 : Thread.next L g ⟨.shfl 2, w, p, x⟩ e =
    shNext e fun n ok => after_shfl_2 L g ⟨.shfl 2, w, p, x⟩ n ok := by rfl

theorem nextR_mbarInit_0 : Thread.next L g ⟨.mbarInit 0, w, p, x⟩ e =
    some (some (after_mbarInit_0 L g ⟨.mbarInit 0, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_1 : Thread.next L g ⟨.mbarInit 1, w, p, x⟩ e =
    some (some (after_mbarInit_1 L g ⟨.mbarInit 1, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_2 : Thread.next L g ⟨.mbarInit 2, w, p, x⟩ e =
    some (some (after_mbarInit_2 L g ⟨.mbarInit 2, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_3 : Thread.next L g ⟨.mbarInit 3, w, p, x⟩ e =
    some (some (after_mbarInit_3 L g ⟨.mbarInit 3, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_4 : Thread.next L g ⟨.mbarInit 4, w, p, x⟩ e =
    some (some (after_mbarInit_4 L g ⟨.mbarInit 4, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_5 : Thread.next L g ⟨.mbarInit 5, w, p, x⟩ e =
    some (some (after_mbarInit_5 L g ⟨.mbarInit 5, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_6 : Thread.next L g ⟨.mbarInit 6, w, p, x⟩ e =
    some (some (after_mbarInit_6 L g ⟨.mbarInit 6, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_7 : Thread.next L g ⟨.mbarInit 7, w, p, x⟩ e =
    some (some (after_mbarInit_7 L g ⟨.mbarInit 7, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_8 : Thread.next L g ⟨.mbarInit 8, w, p, x⟩ e =
    some (some (after_mbarInit_8 L g ⟨.mbarInit 8, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_9 : Thread.next L g ⟨.mbarInit 9, w, p, x⟩ e =
    some (some (after_mbarInit_9 L g ⟨.mbarInit 9, w, p, x⟩)) := by rfl

theorem nextR_mbarInit_10 : Thread.next L g ⟨.mbarInit 10, w, p, x⟩ e =
    some (some (after_mbarInit_10 L g ⟨.mbarInit 10, w, p, x⟩)) := by rfl

theorem nextR_fenceMbarInit_0 : Thread.next L g ⟨.fenceMbarInit 0, w, p, x⟩ e =
    some (some (after_fenceMbarInit_0 L g ⟨.fenceMbarInit 0, w, p, x⟩)) := by rfl

theorem nextR_fenceMbarInit_1 : Thread.next L g ⟨.fenceMbarInit 1, w, p, x⟩ e =
    some (some (after_fenceMbarInit_1 L g ⟨.fenceMbarInit 1, w, p, x⟩)) := by rfl

theorem nextR_fenceMbarInit_2 : Thread.next L g ⟨.fenceMbarInit 2, w, p, x⟩ e =
    some (some (after_fenceMbarInit_2 L g ⟨.fenceMbarInit 2, w, p, x⟩)) := by rfl

theorem nextR_bar_0 : Thread.next L g ⟨.bar 0, w, p, x⟩ e =
    some (some (after_bar_0 L g ⟨.bar 0, w, p, x⟩)) := by rfl

theorem nextR_bar_1 : Thread.next L g ⟨.bar 1, w, p, x⟩ e =
    some (some (after_bar_1 L g ⟨.bar 1, w, p, x⟩)) := by rfl

theorem nextR_bar_2 : Thread.next L g ⟨.bar 2, w, p, x⟩ e =
    some (some (after_bar_2 L g ⟨.bar 2, w, p, x⟩)) := by rfl

theorem nextR_load_0 : Thread.next L g ⟨.load 0, w, p, x⟩ e =
    loadWord e fun y => after_load_0 L g ⟨.load 0, w, p, x⟩ y := by rfl

theorem nextR_load_1 : Thread.next L g ⟨.load 1, w, p, x⟩ e =
    loadWord e fun y => after_load_1 L g ⟨.load 1, w, p, x⟩ y := by rfl

theorem nextR_load_2 : Thread.next L g ⟨.load 2, w, p, x⟩ e =
    loadWord e fun y => after_load_2 L g ⟨.load 2, w, p, x⟩ y := by rfl

theorem nextR_load_3 : Thread.next L g ⟨.load 3, w, p, x⟩ e =
    loadWord e fun y => after_load_3 L g ⟨.load 3, w, p, x⟩ y := by rfl

theorem nextR_load_4 : Thread.next L g ⟨.load 4, w, p, x⟩ e =
    loadWord e fun y => after_load_4 L g ⟨.load 4, w, p, x⟩ y := by rfl

theorem nextR_load_5 : Thread.next L g ⟨.load 5, w, p, x⟩ e =
    loadWord e fun y => after_load_5 L g ⟨.load 5, w, p, x⟩ y := by rfl

theorem nextR_load_6 : Thread.next L g ⟨.load 6, w, p, x⟩ e =
    loadWord e fun y => after_load_6 L g ⟨.load 6, w, p, x⟩ y := by rfl

theorem nextR_load_7 : Thread.next L g ⟨.load 7, w, p, x⟩ e =
    loadWord e fun y => after_load_7 L g ⟨.load 7, w, p, x⟩ y := by rfl

theorem nextR_load_8 : Thread.next L g ⟨.load 8, w, p, x⟩ e =
    loadWord e fun y => after_load_8 L g ⟨.load 8, w, p, x⟩ y := by rfl

theorem nextR_load_9 : Thread.next L g ⟨.load 9, w, p, x⟩ e =
    loadWord e fun y => after_load_9 L g ⟨.load 9, w, p, x⟩ y := by rfl

theorem nextR_load_10 : Thread.next L g ⟨.load 10, w, p, x⟩ e =
    loadWord e fun y => after_load_10 L g ⟨.load 10, w, p, x⟩ y := by rfl

theorem nextR_load_11 : Thread.next L g ⟨.load 11, w, p, x⟩ e =
    loadWord e fun y => after_load_11 L g ⟨.load 11, w, p, x⟩ y := by rfl

theorem nextR_load_12 : Thread.next L g ⟨.load 12, w, p, x⟩ e =
    loadWord e fun y => after_load_12 L g ⟨.load 12, w, p, x⟩ y := by rfl

theorem nextR_load_13 : Thread.next L g ⟨.load 13, w, p, x⟩ e =
    loadWord e fun y => after_load_13 L g ⟨.load 13, w, p, x⟩ y := by rfl

theorem nextR_load_14 : Thread.next L g ⟨.load 14, w, p, x⟩ e =
    loadWord e fun y => after_load_14 L g ⟨.load 14, w, p, x⟩ y := by rfl

theorem nextR_load_15 : Thread.next L g ⟨.load 15, w, p, x⟩ e =
    loadWord e fun y => after_load_15 L g ⟨.load 15, w, p, x⟩ y := by rfl

theorem nextR_load_16 : Thread.next L g ⟨.load 16, w, p, x⟩ e =
    loadWord e fun y => after_load_16 L g ⟨.load 16, w, p, x⟩ y := by rfl

theorem nextR_load_17 : Thread.next L g ⟨.load 17, w, p, x⟩ e =
    loadWord e fun y => after_load_17 L g ⟨.load 17, w, p, x⟩ y := by rfl

theorem nextR_load_18 : Thread.next L g ⟨.load 18, w, p, x⟩ e =
    loadWord e fun y => after_load_18 L g ⟨.load 18, w, p, x⟩ y := by rfl

theorem nextR_load_19 : Thread.next L g ⟨.load 19, w, p, x⟩ e =
    loadWord e fun y => after_load_19 L g ⟨.load 19, w, p, x⟩ y := by rfl

theorem nextR_load_20 : Thread.next L g ⟨.load 20, w, p, x⟩ e =
    loadWord e fun y => after_load_20 L g ⟨.load 20, w, p, x⟩ y := by rfl

theorem nextR_mbarArrive_0 : Thread.next L g ⟨.mbarArrive 0, w, p, x⟩ e =
    some (some (after_mbarArrive_0 L g ⟨.mbarArrive 0, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_0 : Thread.next L g ⟨.tensorCopy 0, w, p, x⟩ e =
    some (some (after_tensorCopy_0 L g ⟨.tensorCopy 0, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_1 : Thread.next L g ⟨.tensorCopy 1, w, p, x⟩ e =
    some (some (after_tensorCopy_1 L g ⟨.tensorCopy 1, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_2 : Thread.next L g ⟨.tensorCopy 2, w, p, x⟩ e =
    some (some (after_tensorCopy_2 L g ⟨.tensorCopy 2, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_3 : Thread.next L g ⟨.tensorCopy 3, w, p, x⟩ e =
    some (some (after_tensorCopy_3 L g ⟨.tensorCopy 3, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_4 : Thread.next L g ⟨.tensorCopy 4, w, p, x⟩ e =
    some (some (after_tensorCopy_4 L g ⟨.tensorCopy 4, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_5 : Thread.next L g ⟨.tensorCopy 5, w, p, x⟩ e =
    some (some (after_tensorCopy_5 L g ⟨.tensorCopy 5, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_6 : Thread.next L g ⟨.tensorCopy 6, w, p, x⟩ e =
    some (some (after_tensorCopy_6 L g ⟨.tensorCopy 6, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_7 : Thread.next L g ⟨.tensorCopy 7, w, p, x⟩ e =
    some (some (after_tensorCopy_7 L g ⟨.tensorCopy 7, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_8 : Thread.next L g ⟨.tensorCopy 8, w, p, x⟩ e =
    some (some (after_tensorCopy_8 L g ⟨.tensorCopy 8, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_9 : Thread.next L g ⟨.tensorCopy 9, w, p, x⟩ e =
    some (some (after_tensorCopy_9 L g ⟨.tensorCopy 9, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_10 : Thread.next L g ⟨.tensorCopy 10, w, p, x⟩ e =
    some (some (after_tensorCopy_10 L g ⟨.tensorCopy 10, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_11 : Thread.next L g ⟨.tensorCopy 11, w, p, x⟩ e =
    some (some (after_tensorCopy_11 L g ⟨.tensorCopy 11, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_12 : Thread.next L g ⟨.tensorCopy 12, w, p, x⟩ e =
    some (some (after_tensorCopy_12 L g ⟨.tensorCopy 12, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_13 : Thread.next L g ⟨.tensorCopy 13, w, p, x⟩ e =
    some (some (after_tensorCopy_13 L g ⟨.tensorCopy 13, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_14 : Thread.next L g ⟨.tensorCopy 14, w, p, x⟩ e =
    some (some (after_tensorCopy_14 L g ⟨.tensorCopy 14, w, p, x⟩)) := by rfl

theorem nextR_tensorCopy_15 : Thread.next L g ⟨.tensorCopy 15, w, p, x⟩ e =
    some (some (after_tensorCopy_15 L g ⟨.tensorCopy 15, w, p, x⟩)) := by rfl

theorem nextR_mbarWait_0 : Thread.next L g ⟨.mbarWait 0, w, p, x⟩ e =
    wtNext e fun ok => after_mbarWait_0 L g ⟨.mbarWait 0, w, p, x⟩ ok := by rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_elect (hL : Launched L) (j : Fin 5) :
    (codeFrom L g d0).StepAt ⟨.elect j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · rcases Nat.lt_or_ge k 1 with h1 | h1
    · have hke : k = 0 := by omega
      subst hke
      exact stepAt_elect_0 w p x
    · have hke : k = 1 := by omega
      subst hke
      exact stepAt_elect_1 w p x
  · rcases Nat.lt_or_ge k 3 with h3 | h3
    · have hke : k = 2 := by omega
      subst hke
      exact stepAt_elect_2 w p x
    · rcases Nat.lt_or_ge k 4 with h4 | h4
      · have hke : k = 3 := by omega
        subst hke
        exact stepAt_elect_3 w p x
      · have hke : k = 4 := by omega
        subst hke
        exact stepAt_elect_4 w p x hL

theorem stepAt_shfl (hL : Launched L) (j : Fin 3) :
    (codeFrom L g d0).StepAt ⟨.shfl j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 1 with h1 | h1
  · have hke : k = 0 := by omega
    subst hke
    exact stepAt_shfl_0 w p x
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · have hke : k = 1 := by omega
      subst hke
      exact stepAt_shfl_1 w p x
    · have hke : k = 2 := by omega
      subst hke
      exact stepAt_shfl_2 w p x

theorem stepAt_mbarInit (hL : Launched L) (j : Fin 11) :
    (codeFrom L g d0).StepAt ⟨.mbarInit j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · rcases Nat.lt_or_ge k 1 with h1 | h1
      · have hke : k = 0 := by omega
        subst hke
        exact stepAt_mbarInit_0 w p x
      · have hke : k = 1 := by omega
        subst hke
        exact stepAt_mbarInit_1 w p x
    · rcases Nat.lt_or_ge k 3 with h3 | h3
      · have hke : k = 2 := by omega
        subst hke
        exact stepAt_mbarInit_2 w p x
      · rcases Nat.lt_or_ge k 4 with h4 | h4
        · have hke : k = 3 := by omega
          subst hke
          exact stepAt_mbarInit_3 w p x
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_mbarInit_4 w p x
  · rcases Nat.lt_or_ge k 8 with h8 | h8
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · have hke : k = 5 := by omega
        subst hke
        exact stepAt_mbarInit_5 w p x
      · rcases Nat.lt_or_ge k 7 with h7 | h7
        · have hke : k = 6 := by omega
          subst hke
          exact stepAt_mbarInit_6 w p x
        · have hke : k = 7 := by omega
          subst hke
          exact stepAt_mbarInit_7 w p x
    · rcases Nat.lt_or_ge k 9 with h9 | h9
      · have hke : k = 8 := by omega
        subst hke
        exact stepAt_mbarInit_8 w p x
      · rcases Nat.lt_or_ge k 10 with h10 | h10
        · have hke : k = 9 := by omega
          subst hke
          exact stepAt_mbarInit_9 w p x
        · have hke : k = 10 := by omega
          subst hke
          exact stepAt_mbarInit_10 w p x

theorem stepAt_fenceMbarInit (hL : Launched L) (j : Fin 3) :
    (codeFrom L g d0).StepAt ⟨.fenceMbarInit j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 1 with h1 | h1
  · have hke : k = 0 := by omega
    subst hke
    exact stepAt_fenceMbarInit_0 w p x
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · have hke : k = 1 := by omega
      subst hke
      exact Ref.flowStepAt Ref.startup_fence_step
    · have hke : k = 2 := by omega
      subst hke
      exact stepAt_fenceMbarInit_2 w p x

theorem stepAt_bar (hL : Launched L) (j : Fin 10) :
    (codeFrom L g d0).StepAt ⟨.bar j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · rcases Nat.lt_or_ge k 1 with h1 | h1
      · have hke : k = 0 := by omega
        subst hke
        exact stepAt_bar_0 w p x
      · have hke : k = 1 := by omega
        subst hke
        exact stepAt_bar_1 w p x
    · rcases Nat.lt_or_ge k 3 with h3 | h3
      · have hke : k = 2 := by omega
        subst hke
        exact stepAt_bar_2 w p x
      · rcases Nat.lt_or_ge k 4 with h4 | h4
        · have hke : k = 3 := by omega
          subst hke
          exact Ref.flowStepAt (Ref.Conversion.barrier_step L g d0 w p x)
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_bar_4 w p x hL
  · rcases Nat.lt_or_ge k 7 with h7 | h7
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · have hke : k = 5 := by omega
        subst hke
        exact stepAt_bar_5 w p x hL
      · have hke : k = 6 := by omega
        subst hke
        exact Ref.flowStepAt Ref.compute_bar_step
    · rcases Nat.lt_or_ge k 8 with h8 | h8
      · have hke : k = 7 := by omega
        subst hke
        exact stepAt_bar_7 w p x hL
      · rcases Nat.lt_or_ge k 9 with h9 | h9
        · have hke : k = 8 := by omega
          subst hke
          exact Ref.flowStepAt (Ref.Epilogue.store_barrier_step hL)
        · have hke : k = 9 := by omega
          subst hke
          exact Ref.flowStepAt Ref.Epilogue.final_bar_step

theorem stepAt_load (hL : Launched L) (j : Fin 178) :
    (codeFrom L g d0).StepAt ⟨.load j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 89 with h89 | h89
  · rcases Nat.lt_or_ge k 44 with h44 | h44
    · rcases Nat.lt_or_ge k 22 with h22 | h22
      · rcases Nat.lt_or_ge k 11 with h11 | h11
        · rcases Nat.lt_or_ge k 5 with h5 | h5
          · rcases Nat.lt_or_ge k 2 with h2 | h2
            · rcases Nat.lt_or_ge k 1 with h1 | h1
              · have hke : k = 0 := by omega
                subst hke
                exact stepAt_load_0 w p x
              · have hke : k = 1 := by omega
                subst hke
                exact stepAt_load_1 w p x
            · rcases Nat.lt_or_ge k 3 with h3 | h3
              · have hke : k = 2 := by omega
                subst hke
                exact stepAt_load_2 w p x
              · rcases Nat.lt_or_ge k 4 with h4 | h4
                · have hke : k = 3 := by omega
                  subst hke
                  exact stepAt_load_3 w p x
                · have hke : k = 4 := by omega
                  subst hke
                  exact stepAt_load_4 w p x
          · rcases Nat.lt_or_ge k 8 with h8 | h8
            · rcases Nat.lt_or_ge k 6 with h6 | h6
              · have hke : k = 5 := by omega
                subst hke
                exact stepAt_load_5 w p x
              · rcases Nat.lt_or_ge k 7 with h7 | h7
                · have hke : k = 6 := by omega
                  subst hke
                  exact stepAt_load_6 w p x
                · have hke : k = 7 := by omega
                  subst hke
                  exact stepAt_load_7 w p x
            · rcases Nat.lt_or_ge k 9 with h9 | h9
              · have hke : k = 8 := by omega
                subst hke
                exact stepAt_load_8 w p x
              · rcases Nat.lt_or_ge k 10 with h10 | h10
                · have hke : k = 9 := by omega
                  subst hke
                  exact stepAt_load_9 w p x
                · have hke : k = 10 := by omega
                  subst hke
                  exact stepAt_load_10 w p x
        · rcases Nat.lt_or_ge k 16 with h16 | h16
          · rcases Nat.lt_or_ge k 13 with h13 | h13
            · rcases Nat.lt_or_ge k 12 with h12 | h12
              · have hke : k = 11 := by omega
                subst hke
                exact stepAt_load_11 w p x
              · have hke : k = 12 := by omega
                subst hke
                exact stepAt_load_12 w p x
            · rcases Nat.lt_or_ge k 14 with h14 | h14
              · have hke : k = 13 := by omega
                subst hke
                exact stepAt_load_13 w p x
              · rcases Nat.lt_or_ge k 15 with h15 | h15
                · have hke : k = 14 := by omega
                  subst hke
                  exact stepAt_load_14 w p x
                · have hke : k = 15 := by omega
                  subst hke
                  exact stepAt_load_15 w p x
          · rcases Nat.lt_or_ge k 19 with h19 | h19
            · rcases Nat.lt_or_ge k 17 with h17 | h17
              · have hke : k = 16 := by omega
                subst hke
                exact stepAt_load_16 w p x
              · rcases Nat.lt_or_ge k 18 with h18 | h18
                · have hke : k = 17 := by omega
                  subst hke
                  exact stepAt_load_17 w p x
                · have hke : k = 18 := by omega
                  subst hke
                  exact stepAt_load_18 w p x
            · rcases Nat.lt_or_ge k 20 with h20 | h20
              · have hke : k = 19 := by omega
                subst hke
                exact stepAt_load_19 w p x
              · rcases Nat.lt_or_ge k 21 with h21 | h21
                · have hke : k = 20 := by omega
                  subst hke
                  exact stepAt_load_20 w p x
                · have hke : k = 21 := by omega
                  subst hke
                  exact stepAt_load_21 w p x
      · rcases Nat.lt_or_ge k 33 with h33 | h33
        · rcases Nat.lt_or_ge k 27 with h27 | h27
          · rcases Nat.lt_or_ge k 24 with h24 | h24
            · rcases Nat.lt_or_ge k 23 with h23 | h23
              · have hke : k = 22 := by omega
                subst hke
                exact stepAt_load_22 w p x
              · have hke : k = 23 := by omega
                subst hke
                exact stepAt_load_23 w p x
            · rcases Nat.lt_or_ge k 25 with h25 | h25
              · have hke : k = 24 := by omega
                subst hke
                exact stepAt_load_24 w p x
              · rcases Nat.lt_or_ge k 26 with h26 | h26
                · have hke : k = 25 := by omega
                  subst hke
                  exact stepAt_load_25 w p x
                · have hke : k = 26 := by omega
                  subst hke
                  exact stepAt_load_26 w p x
          · rcases Nat.lt_or_ge k 30 with h30 | h30
            · rcases Nat.lt_or_ge k 28 with h28 | h28
              · have hke : k = 27 := by omega
                subst hke
                exact stepAt_load_27 w p x
              · rcases Nat.lt_or_ge k 29 with h29 | h29
                · have hke : k = 28 := by omega
                  subst hke
                  exact stepAt_load_28 w p x
                · have hke : k = 29 := by omega
                  subst hke
                  exact stepAt_load_29 w p x
            · rcases Nat.lt_or_ge k 31 with h31 | h31
              · have hke : k = 30 := by omega
                subst hke
                exact stepAt_load_30 w p x
              · rcases Nat.lt_or_ge k 32 with h32 | h32
                · have hke : k = 31 := by omega
                  subst hke
                  exact stepAt_load_31 w p x
                · have hke : k = 32 := by omega
                  subst hke
                  exact stepAt_load_32 w p x
        · rcases Nat.lt_or_ge k 38 with h38 | h38
          · rcases Nat.lt_or_ge k 35 with h35 | h35
            · rcases Nat.lt_or_ge k 34 with h34 | h34
              · have hke : k = 33 := by omega
                subst hke
                exact stepAt_load_33 w p x
              · have hke : k = 34 := by omega
                subst hke
                exact stepAt_load_34 w p x
            · rcases Nat.lt_or_ge k 36 with h36 | h36
              · have hke : k = 35 := by omega
                subst hke
                exact stepAt_load_35 w p x
              · rcases Nat.lt_or_ge k 37 with h37 | h37
                · have hke : k = 36 := by omega
                  subst hke
                  exact stepAt_load_36 w p x
                · have hke : k = 37 := by omega
                  subst hke
                  exact stepAt_load_37 w p x
          · rcases Nat.lt_or_ge k 41 with h41 | h41
            · rcases Nat.lt_or_ge k 39 with h39 | h39
              · have hke : k = 38 := by omega
                subst hke
                exact stepAt_load_38 w p x
              · rcases Nat.lt_or_ge k 40 with h40 | h40
                · have hke : k = 39 := by omega
                  subst hke
                  exact stepAt_load_39 w p x
                · have hke : k = 40 := by omega
                  subst hke
                  exact stepAt_load_40 w p x
            · rcases Nat.lt_or_ge k 42 with h42 | h42
              · have hke : k = 41 := by omega
                subst hke
                exact stepAt_load_41 w p x
              · rcases Nat.lt_or_ge k 43 with h43 | h43
                · have hke : k = 42 := by omega
                  subst hke
                  exact stepAt_load_42 w p x
                · have hke : k = 43 := by omega
                  subst hke
                  exact stepAt_load_43 w p x
    · rcases Nat.lt_or_ge k 66 with h66 | h66
      · rcases Nat.lt_or_ge k 55 with h55 | h55
        · rcases Nat.lt_or_ge k 49 with h49 | h49
          · rcases Nat.lt_or_ge k 46 with h46 | h46
            · rcases Nat.lt_or_ge k 45 with h45 | h45
              · have hke : k = 44 := by omega
                subst hke
                exact stepAt_load_44 w p x
              · have hke : k = 45 := by omega
                subst hke
                exact stepAt_load_45 w p x
            · rcases Nat.lt_or_ge k 47 with h47 | h47
              · have hke : k = 46 := by omega
                subst hke
                exact stepAt_load_46 w p x
              · rcases Nat.lt_or_ge k 48 with h48 | h48
                · have hke : k = 47 := by omega
                  subst hke
                  exact stepAt_load_47 w p x
                · have hke : k = 48 := by omega
                  subst hke
                  exact stepAt_load_48 w p x
          · rcases Nat.lt_or_ge k 52 with h52 | h52
            · rcases Nat.lt_or_ge k 50 with h50 | h50
              · have hke : k = 49 := by omega
                subst hke
                exact stepAt_load_49 w p x
              · rcases Nat.lt_or_ge k 51 with h51 | h51
                · have hke : k = 50 := by omega
                  subst hke
                  exact stepAt_load_50 w p x
                · have hke : k = 51 := by omega
                  subst hke
                  exact stepAt_load_51 w p x
            · rcases Nat.lt_or_ge k 53 with h53 | h53
              · have hke : k = 52 := by omega
                subst hke
                exact stepAt_load_52 w p x
              · rcases Nat.lt_or_ge k 54 with h54 | h54
                · have hke : k = 53 := by omega
                  subst hke
                  exact stepAt_load_53 w p x
                · have hke : k = 54 := by omega
                  subst hke
                  exact stepAt_load_54 w p x
        · rcases Nat.lt_or_ge k 60 with h60 | h60
          · rcases Nat.lt_or_ge k 57 with h57 | h57
            · rcases Nat.lt_or_ge k 56 with h56 | h56
              · have hke : k = 55 := by omega
                subst hke
                exact stepAt_load_55 w p x
              · have hke : k = 56 := by omega
                subst hke
                exact stepAt_load_56 w p x
            · rcases Nat.lt_or_ge k 58 with h58 | h58
              · have hke : k = 57 := by omega
                subst hke
                exact stepAt_load_57 w p x
              · rcases Nat.lt_or_ge k 59 with h59 | h59
                · have hke : k = 58 := by omega
                  subst hke
                  exact stepAt_load_58 w p x
                · have hke : k = 59 := by omega
                  subst hke
                  exact stepAt_load_59 w p x
          · rcases Nat.lt_or_ge k 63 with h63 | h63
            · rcases Nat.lt_or_ge k 61 with h61 | h61
              · have hke : k = 60 := by omega
                subst hke
                exact stepAt_load_60 w p x
              · rcases Nat.lt_or_ge k 62 with h62 | h62
                · have hke : k = 61 := by omega
                  subst hke
                  exact stepAt_load_61 w p x
                · have hke : k = 62 := by omega
                  subst hke
                  exact stepAt_load_62 w p x
            · rcases Nat.lt_or_ge k 64 with h64 | h64
              · have hke : k = 63 := by omega
                subst hke
                exact stepAt_load_63 w p x
              · rcases Nat.lt_or_ge k 65 with h65 | h65
                · have hke : k = 64 := by omega
                  subst hke
                  exact stepAt_load_64 w p x
                · have hke : k = 65 := by omega
                  subst hke
                  exact stepAt_load_65 w p x
      · rcases Nat.lt_or_ge k 77 with h77 | h77
        · rcases Nat.lt_or_ge k 71 with h71 | h71
          · rcases Nat.lt_or_ge k 68 with h68 | h68
            · rcases Nat.lt_or_ge k 67 with h67 | h67
              · have hke : k = 66 := by omega
                subst hke
                exact stepAt_load_66 w p x
              · have hke : k = 67 := by omega
                subst hke
                exact stepAt_load_67 w p x
            · rcases Nat.lt_or_ge k 69 with h69 | h69
              · have hke : k = 68 := by omega
                subst hke
                exact stepAt_load_68 w p x
              · rcases Nat.lt_or_ge k 70 with h70 | h70
                · have hke : k = 69 := by omega
                  subst hke
                  exact stepAt_load_69 w p x
                · have hke : k = 70 := by omega
                  subst hke
                  exact stepAt_load_70 w p x
          · rcases Nat.lt_or_ge k 74 with h74 | h74
            · rcases Nat.lt_or_ge k 72 with h72 | h72
              · have hke : k = 71 := by omega
                subst hke
                exact stepAt_load_71 w p x
              · rcases Nat.lt_or_ge k 73 with h73 | h73
                · have hke : k = 72 := by omega
                  subst hke
                  exact stepAt_load_72 w p x
                · have hke : k = 73 := by omega
                  subst hke
                  exact stepAt_load_73 w p x
            · rcases Nat.lt_or_ge k 75 with h75 | h75
              · have hke : k = 74 := by omega
                subst hke
                exact stepAt_load_74 w p x
              · rcases Nat.lt_or_ge k 76 with h76 | h76
                · have hke : k = 75 := by omega
                  subst hke
                  exact stepAt_load_75 w p x
                · have hke : k = 76 := by omega
                  subst hke
                  exact stepAt_load_76 w p x
        · rcases Nat.lt_or_ge k 83 with h83 | h83
          · rcases Nat.lt_or_ge k 80 with h80 | h80
            · rcases Nat.lt_or_ge k 78 with h78 | h78
              · have hke : k = 77 := by omega
                subst hke
                exact stepAt_load_77 w p x
              · rcases Nat.lt_or_ge k 79 with h79 | h79
                · have hke : k = 78 := by omega
                  subst hke
                  exact stepAt_load_78 w p x
                · have hke : k = 79 := by omega
                  subst hke
                  exact stepAt_load_79 w p x
            · rcases Nat.lt_or_ge k 81 with h81 | h81
              · have hke : k = 80 := by omega
                subst hke
                exact stepAt_load_80 w p x
              · rcases Nat.lt_or_ge k 82 with h82 | h82
                · have hke : k = 81 := by omega
                  subst hke
                  exact stepAt_load_81 w p x
                · have hke : k = 82 := by omega
                  subst hke
                  exact stepAt_load_82 w p x
          · rcases Nat.lt_or_ge k 86 with h86 | h86
            · rcases Nat.lt_or_ge k 84 with h84 | h84
              · have hke : k = 83 := by omega
                subst hke
                exact stepAt_load_83 w p x
              · rcases Nat.lt_or_ge k 85 with h85 | h85
                · have hke : k = 84 := by omega
                  subst hke
                  exact stepAt_load_84 w p x
                · have hke : k = 85 := by omega
                  subst hke
                  exact stepAt_load_85 w p x
            · rcases Nat.lt_or_ge k 87 with h87 | h87
              · have hke : k = 86 := by omega
                subst hke
                exact stepAt_load_86 w p x
              · rcases Nat.lt_or_ge k 88 with h88 | h88
                · have hke : k = 87 := by omega
                  subst hke
                  exact stepAt_load_87 w p x
                · have hke : k = 88 := by omega
                  subst hke
                  exact stepAt_load_88 w p x
  · rcases Nat.lt_or_ge k 133 with h133 | h133
    · rcases Nat.lt_or_ge k 111 with h111 | h111
      · rcases Nat.lt_or_ge k 100 with h100 | h100
        · rcases Nat.lt_or_ge k 94 with h94 | h94
          · rcases Nat.lt_or_ge k 91 with h91 | h91
            · rcases Nat.lt_or_ge k 90 with h90 | h90
              · have hke : k = 89 := by omega
                subst hke
                exact stepAt_load_89 w p x
              · have hke : k = 90 := by omega
                subst hke
                exact stepAt_load_90 w p x
            · rcases Nat.lt_or_ge k 92 with h92 | h92
              · have hke : k = 91 := by omega
                subst hke
                exact stepAt_load_91 w p x
              · rcases Nat.lt_or_ge k 93 with h93 | h93
                · have hke : k = 92 := by omega
                  subst hke
                  exact stepAt_load_92 w p x
                · have hke : k = 93 := by omega
                  subst hke
                  exact stepAt_load_93 w p x
          · rcases Nat.lt_or_ge k 97 with h97 | h97
            · rcases Nat.lt_or_ge k 95 with h95 | h95
              · have hke : k = 94 := by omega
                subst hke
                exact stepAt_load_94 w p x
              · rcases Nat.lt_or_ge k 96 with h96 | h96
                · have hke : k = 95 := by omega
                  subst hke
                  exact stepAt_load_95 w p x
                · have hke : k = 96 := by omega
                  subst hke
                  exact stepAt_load_96 w p x
            · rcases Nat.lt_or_ge k 98 with h98 | h98
              · have hke : k = 97 := by omega
                subst hke
                exact stepAt_load_97 w p x
              · rcases Nat.lt_or_ge k 99 with h99 | h99
                · have hke : k = 98 := by omega
                  subst hke
                  exact stepAt_load_98 w p x
                · have hke : k = 99 := by omega
                  subst hke
                  exact stepAt_load_99 w p x
        · rcases Nat.lt_or_ge k 105 with h105 | h105
          · rcases Nat.lt_or_ge k 102 with h102 | h102
            · rcases Nat.lt_or_ge k 101 with h101 | h101
              · have hke : k = 100 := by omega
                subst hke
                exact stepAt_load_100 w p x
              · have hke : k = 101 := by omega
                subst hke
                exact stepAt_load_101 w p x
            · rcases Nat.lt_or_ge k 103 with h103 | h103
              · have hke : k = 102 := by omega
                subst hke
                exact stepAt_load_102 w p x
              · rcases Nat.lt_or_ge k 104 with h104 | h104
                · have hke : k = 103 := by omega
                  subst hke
                  exact stepAt_load_103 w p x
                · have hke : k = 104 := by omega
                  subst hke
                  exact stepAt_load_104 w p x
          · rcases Nat.lt_or_ge k 108 with h108 | h108
            · rcases Nat.lt_or_ge k 106 with h106 | h106
              · have hke : k = 105 := by omega
                subst hke
                exact stepAt_load_105 w p x
              · rcases Nat.lt_or_ge k 107 with h107 | h107
                · have hke : k = 106 := by omega
                  subst hke
                  exact stepAt_load_106 w p x
                · have hke : k = 107 := by omega
                  subst hke
                  exact stepAt_load_107 w p x
            · rcases Nat.lt_or_ge k 109 with h109 | h109
              · have hke : k = 108 := by omega
                subst hke
                exact stepAt_load_108 w p x
              · rcases Nat.lt_or_ge k 110 with h110 | h110
                · have hke : k = 109 := by omega
                  subst hke
                  exact stepAt_load_109 w p x
                · have hke : k = 110 := by omega
                  subst hke
                  exact stepAt_load_110 w p x
      · rcases Nat.lt_or_ge k 122 with h122 | h122
        · rcases Nat.lt_or_ge k 116 with h116 | h116
          · rcases Nat.lt_or_ge k 113 with h113 | h113
            · rcases Nat.lt_or_ge k 112 with h112 | h112
              · have hke : k = 111 := by omega
                subst hke
                exact stepAt_load_111 w p x
              · have hke : k = 112 := by omega
                subst hke
                exact stepAt_load_112 w p x
            · rcases Nat.lt_or_ge k 114 with h114 | h114
              · have hke : k = 113 := by omega
                subst hke
                exact stepAt_load_113 w p x
              · rcases Nat.lt_or_ge k 115 with h115 | h115
                · have hke : k = 114 := by omega
                  subst hke
                  exact stepAt_load_114 w p x
                · have hke : k = 115 := by omega
                  subst hke
                  exact stepAt_load_115 w p x
          · rcases Nat.lt_or_ge k 119 with h119 | h119
            · rcases Nat.lt_or_ge k 117 with h117 | h117
              · have hke : k = 116 := by omega
                subst hke
                exact stepAt_load_116 w p x
              · rcases Nat.lt_or_ge k 118 with h118 | h118
                · have hke : k = 117 := by omega
                  subst hke
                  exact stepAt_load_117 w p x
                · have hke : k = 118 := by omega
                  subst hke
                  exact stepAt_load_118 w p x
            · rcases Nat.lt_or_ge k 120 with h120 | h120
              · have hke : k = 119 := by omega
                subst hke
                exact stepAt_load_119 w p x
              · rcases Nat.lt_or_ge k 121 with h121 | h121
                · have hke : k = 120 := by omega
                  subst hke
                  exact stepAt_load_120 w p x
                · have hke : k = 121 := by omega
                  subst hke
                  exact stepAt_load_121 w p x
        · rcases Nat.lt_or_ge k 127 with h127 | h127
          · rcases Nat.lt_or_ge k 124 with h124 | h124
            · rcases Nat.lt_or_ge k 123 with h123 | h123
              · have hke : k = 122 := by omega
                subst hke
                exact stepAt_load_122 w p x
              · have hke : k = 123 := by omega
                subst hke
                exact stepAt_load_123 w p x
            · rcases Nat.lt_or_ge k 125 with h125 | h125
              · have hke : k = 124 := by omega
                subst hke
                exact stepAt_load_124 w p x
              · rcases Nat.lt_or_ge k 126 with h126 | h126
                · have hke : k = 125 := by omega
                  subst hke
                  exact stepAt_load_125 w p x
                · have hke : k = 126 := by omega
                  subst hke
                  exact stepAt_load_126 w p x
          · rcases Nat.lt_or_ge k 130 with h130 | h130
            · rcases Nat.lt_or_ge k 128 with h128 | h128
              · have hke : k = 127 := by omega
                subst hke
                exact stepAt_load_127 w p x
              · rcases Nat.lt_or_ge k 129 with h129 | h129
                · have hke : k = 128 := by omega
                  subst hke
                  exact stepAt_load_128 w p x
                · have hke : k = 129 := by omega
                  subst hke
                  exact stepAt_load_129 w p x
            · rcases Nat.lt_or_ge k 131 with h131 | h131
              · have hke : k = 130 := by omega
                subst hke
                exact stepAt_load_130 w p x
              · rcases Nat.lt_or_ge k 132 with h132 | h132
                · have hke : k = 131 := by omega
                  subst hke
                  exact stepAt_load_131 w p x
                · have hke : k = 132 := by omega
                  subst hke
                  exact stepAt_load_132 w p x
    · rcases Nat.lt_or_ge k 155 with h155 | h155
      · rcases Nat.lt_or_ge k 144 with h144 | h144
        · rcases Nat.lt_or_ge k 138 with h138 | h138
          · rcases Nat.lt_or_ge k 135 with h135 | h135
            · rcases Nat.lt_or_ge k 134 with h134 | h134
              · have hke : k = 133 := by omega
                subst hke
                exact stepAt_load_133 w p x
              · have hke : k = 134 := by omega
                subst hke
                exact stepAt_load_134 w p x
            · rcases Nat.lt_or_ge k 136 with h136 | h136
              · have hke : k = 135 := by omega
                subst hke
                exact stepAt_load_135 w p x
              · rcases Nat.lt_or_ge k 137 with h137 | h137
                · have hke : k = 136 := by omega
                  subst hke
                  exact stepAt_load_136 w p x
                · have hke : k = 137 := by omega
                  subst hke
                  exact stepAt_load_137 w p x
          · rcases Nat.lt_or_ge k 141 with h141 | h141
            · rcases Nat.lt_or_ge k 139 with h139 | h139
              · have hke : k = 138 := by omega
                subst hke
                exact stepAt_load_138 w p x
              · rcases Nat.lt_or_ge k 140 with h140 | h140
                · have hke : k = 139 := by omega
                  subst hke
                  exact stepAt_load_139 w p x
                · have hke : k = 140 := by omega
                  subst hke
                  exact stepAt_load_140 w p x
            · rcases Nat.lt_or_ge k 142 with h142 | h142
              · have hke : k = 141 := by omega
                subst hke
                exact stepAt_load_141 w p x
              · rcases Nat.lt_or_ge k 143 with h143 | h143
                · have hke : k = 142 := by omega
                  subst hke
                  exact stepAt_load_142 w p x
                · have hke : k = 143 := by omega
                  subst hke
                  exact stepAt_load_143 w p x
        · rcases Nat.lt_or_ge k 149 with h149 | h149
          · rcases Nat.lt_or_ge k 146 with h146 | h146
            · rcases Nat.lt_or_ge k 145 with h145 | h145
              · have hke : k = 144 := by omega
                subst hke
                exact stepAt_load_144 w p x
              · have hke : k = 145 := by omega
                subst hke
                exact stepAt_load_145 w p x
            · rcases Nat.lt_or_ge k 147 with h147 | h147
              · have hke : k = 146 := by omega
                subst hke
                exact stepAt_load_146 w p x
              · rcases Nat.lt_or_ge k 148 with h148 | h148
                · have hke : k = 147 := by omega
                  subst hke
                  exact stepAt_load_147 w p x
                · have hke : k = 148 := by omega
                  subst hke
                  exact stepAt_load_148 w p x
          · rcases Nat.lt_or_ge k 152 with h152 | h152
            · rcases Nat.lt_or_ge k 150 with h150 | h150
              · have hke : k = 149 := by omega
                subst hke
                exact stepAt_load_149 w p x
              · rcases Nat.lt_or_ge k 151 with h151 | h151
                · have hke : k = 150 := by omega
                  subst hke
                  exact stepAt_load_150 w p x
                · have hke : k = 151 := by omega
                  subst hke
                  exact stepAt_load_151 w p x
            · rcases Nat.lt_or_ge k 153 with h153 | h153
              · have hke : k = 152 := by omega
                subst hke
                exact stepAt_load_152 w p x
              · rcases Nat.lt_or_ge k 154 with h154 | h154
                · have hke : k = 153 := by omega
                  subst hke
                  exact stepAt_load_153 w p x
                · have hke : k = 154 := by omega
                  subst hke
                  exact stepAt_load_154 w p x
      · rcases Nat.lt_or_ge k 166 with h166 | h166
        · rcases Nat.lt_or_ge k 160 with h160 | h160
          · rcases Nat.lt_or_ge k 157 with h157 | h157
            · rcases Nat.lt_or_ge k 156 with h156 | h156
              · have hke : k = 155 := by omega
                subst hke
                exact stepAt_load_155 w p x
              · have hke : k = 156 := by omega
                subst hke
                exact stepAt_load_156 w p x
            · rcases Nat.lt_or_ge k 158 with h158 | h158
              · have hke : k = 157 := by omega
                subst hke
                exact stepAt_load_157 w p x
              · rcases Nat.lt_or_ge k 159 with h159 | h159
                · have hke : k = 158 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.CarryLoad.last_load_step
                · have hke : k = 159 := by omega
                  subst hke
                  exact stepAt_load_159 w p x
          · rcases Nat.lt_or_ge k 163 with h163 | h163
            · rcases Nat.lt_or_ge k 161 with h161 | h161
              · have hke : k = 160 := by omega
                subst hke
                exact stepAt_load_160 w p x
              · rcases Nat.lt_or_ge k 162 with h162 | h162
                · have hke : k = 161 := by omega
                  subst hke
                  exact stepAt_load_161 w p x
                · have hke : k = 162 := by omega
                  subst hke
                  exact stepAt_load_162 w p x
            · rcases Nat.lt_or_ge k 164 with h164 | h164
              · have hke : k = 163 := by omega
                subst hke
                exact stepAt_load_163 w p x
              · rcases Nat.lt_or_ge k 165 with h165 | h165
                · have hke : k = 164 := by omega
                  subst hke
                  exact stepAt_load_164 w p x
                · have hke : k = 165 := by omega
                  subst hke
                  exact stepAt_load_165 w p x
        · rcases Nat.lt_or_ge k 172 with h172 | h172
          · rcases Nat.lt_or_ge k 169 with h169 | h169
            · rcases Nat.lt_or_ge k 167 with h167 | h167
              · have hke : k = 166 := by omega
                subst hke
                exact stepAt_load_166 w p x
              · rcases Nat.lt_or_ge k 168 with h168 | h168
                · have hke : k = 167 := by omega
                  subst hke
                  exact stepAt_load_167 w p x
                · have hke : k = 168 := by omega
                  subst hke
                  exact stepAt_load_168 w p x
            · rcases Nat.lt_or_ge k 170 with h170 | h170
              · have hke : k = 169 := by omega
                subst hke
                exact stepAt_load_169 w p x
              · rcases Nat.lt_or_ge k 171 with h171 | h171
                · have hke : k = 170 := by omega
                  subst hke
                  exact stepAt_load_170 w p x
                · have hke : k = 171 := by omega
                  subst hke
                  exact stepAt_load_171 w p x
          · rcases Nat.lt_or_ge k 175 with h175 | h175
            · rcases Nat.lt_or_ge k 173 with h173 | h173
              · have hke : k = 172 := by omega
                subst hke
                exact stepAt_load_172 w p x
              · rcases Nat.lt_or_ge k 174 with h174 | h174
                · have hke : k = 173 := by omega
                  subst hke
                  exact stepAt_load_173 w p x
                · have hke : k = 174 := by omega
                  subst hke
                  exact stepAt_load_174 w p x
            · rcases Nat.lt_or_ge k 176 with h176 | h176
              · have hke : k = 175 := by omega
                subst hke
                exact stepAt_load_175 w p x
              · rcases Nat.lt_or_ge k 177 with h177 | h177
                · have hke : k = 176 := by omega
                  subst hke
                  exact stepAt_load_176 w p x
                · have hke : k = 177 := by omega
                  subst hke
                  exact stepAt_load_177 w p x

theorem stepAt_mbarArrive (hL : Launched L) (j : Fin 7) :
    (codeFrom L g d0).StepAt ⟨.mbarArrive j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · rcases Nat.lt_or_ge k 1 with h1 | h1
    · have hke : k = 0 := by omega
      subst hke
      exact stepAt_mbarArrive_0 w p x
    · rcases Nat.lt_or_ge k 2 with h2 | h2
      · have hke : k = 1 := by omega
        subst hke
        exact stepAt_mbarArrive_1 w p x
      · have hke : k = 2 := by omega
        subst hke
        exact stepAt_mbarArrive_2 w p x
  · rcases Nat.lt_or_ge k 5 with h5 | h5
    · rcases Nat.lt_or_ge k 4 with h4 | h4
      · have hke : k = 3 := by omega
        subst hke
        exact stepAt_mbarArrive_3 w p x hL
      · have hke : k = 4 := by omega
        subst hke
        exact stepAt_mbarArrive_4 w p x hL
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · have hke : k = 5 := by omega
        subst hke
        exact stepAt_mbarArrive_5 w p x
      · have hke : k = 6 := by omega
        subst hke
        exact stepAt_mbarArrive_6 w p x

theorem stepAt_tensorCopy (hL : Launched L) (j : Fin 258) :
    (codeFrom L g d0).StepAt ⟨.tensorCopy j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 129 with h129 | h129
  · rcases Nat.lt_or_ge k 64 with h64 | h64
    · rcases Nat.lt_or_ge k 32 with h32 | h32
      · rcases Nat.lt_or_ge k 16 with h16 | h16
        · rcases Nat.lt_or_ge k 8 with h8 | h8
          · rcases Nat.lt_or_ge k 4 with h4 | h4
            · rcases Nat.lt_or_ge k 2 with h2 | h2
              · rcases Nat.lt_or_ge k 1 with h1 | h1
                · have hke : k = 0 := by omega
                  subst hke
                  exact stepAt_tensorCopy_0 w p x
                · have hke : k = 1 := by omega
                  subst hke
                  exact stepAt_tensorCopy_1 w p x
              · rcases Nat.lt_or_ge k 3 with h3 | h3
                · have hke : k = 2 := by omega
                  subst hke
                  exact stepAt_tensorCopy_2 w p x
                · have hke : k = 3 := by omega
                  subst hke
                  exact stepAt_tensorCopy_3 w p x
            · rcases Nat.lt_or_ge k 6 with h6 | h6
              · rcases Nat.lt_or_ge k 5 with h5 | h5
                · have hke : k = 4 := by omega
                  subst hke
                  exact stepAt_tensorCopy_4 w p x
                · have hke : k = 5 := by omega
                  subst hke
                  exact stepAt_tensorCopy_5 w p x
              · rcases Nat.lt_or_ge k 7 with h7 | h7
                · have hke : k = 6 := by omega
                  subst hke
                  exact stepAt_tensorCopy_6 w p x
                · have hke : k = 7 := by omega
                  subst hke
                  exact stepAt_tensorCopy_7 w p x
          · rcases Nat.lt_or_ge k 12 with h12 | h12
            · rcases Nat.lt_or_ge k 10 with h10 | h10
              · rcases Nat.lt_or_ge k 9 with h9 | h9
                · have hke : k = 8 := by omega
                  subst hke
                  exact stepAt_tensorCopy_8 w p x
                · have hke : k = 9 := by omega
                  subst hke
                  exact stepAt_tensorCopy_9 w p x
              · rcases Nat.lt_or_ge k 11 with h11 | h11
                · have hke : k = 10 := by omega
                  subst hke
                  exact stepAt_tensorCopy_10 w p x
                · have hke : k = 11 := by omega
                  subst hke
                  exact stepAt_tensorCopy_11 w p x
            · rcases Nat.lt_or_ge k 14 with h14 | h14
              · rcases Nat.lt_or_ge k 13 with h13 | h13
                · have hke : k = 12 := by omega
                  subst hke
                  exact stepAt_tensorCopy_12 w p x
                · have hke : k = 13 := by omega
                  subst hke
                  exact stepAt_tensorCopy_13 w p x
              · rcases Nat.lt_or_ge k 15 with h15 | h15
                · have hke : k = 14 := by omega
                  subst hke
                  exact stepAt_tensorCopy_14 w p x
                · have hke : k = 15 := by omega
                  subst hke
                  exact stepAt_tensorCopy_15 w p x
        · rcases Nat.lt_or_ge k 24 with h24 | h24
          · rcases Nat.lt_or_ge k 20 with h20 | h20
            · rcases Nat.lt_or_ge k 18 with h18 | h18
              · rcases Nat.lt_or_ge k 17 with h17 | h17
                · have hke : k = 16 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_16_step
                · have hke : k = 17 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_17_step
              · rcases Nat.lt_or_ge k 19 with h19 | h19
                · have hke : k = 18 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_18_step
                · have hke : k = 19 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_19_step
            · rcases Nat.lt_or_ge k 22 with h22 | h22
              · rcases Nat.lt_or_ge k 21 with h21 | h21
                · have hke : k = 20 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_20_step
                · have hke : k = 21 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_21_step
              · rcases Nat.lt_or_ge k 23 with h23 | h23
                · have hke : k = 22 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_22_step
                · have hke : k = 23 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_23_step
          · rcases Nat.lt_or_ge k 28 with h28 | h28
            · rcases Nat.lt_or_ge k 26 with h26 | h26
              · rcases Nat.lt_or_ge k 25 with h25 | h25
                · have hke : k = 24 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_24_step
                · have hke : k = 25 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_25_step
              · rcases Nat.lt_or_ge k 27 with h27 | h27
                · have hke : k = 26 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_26_step
                · have hke : k = 27 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_27_step
            · rcases Nat.lt_or_ge k 30 with h30 | h30
              · rcases Nat.lt_or_ge k 29 with h29 | h29
                · have hke : k = 28 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_28_step
                · have hke : k = 29 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_29_step
              · rcases Nat.lt_or_ge k 31 with h31 | h31
                · have hke : k = 30 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_30_step
                · have hke : k = 31 := by omega
                  subst hke
                  exact stepAt_tensorCopy_31 w p x
      · rcases Nat.lt_or_ge k 48 with h48 | h48
        · rcases Nat.lt_or_ge k 40 with h40 | h40
          · rcases Nat.lt_or_ge k 36 with h36 | h36
            · rcases Nat.lt_or_ge k 34 with h34 | h34
              · rcases Nat.lt_or_ge k 33 with h33 | h33
                · have hke : k = 32 := by omega
                  subst hke
                  exact stepAt_tensorCopy_32 w p x
                · have hke : k = 33 := by omega
                  subst hke
                  exact stepAt_tensorCopy_33 w p x
              · rcases Nat.lt_or_ge k 35 with h35 | h35
                · have hke : k = 34 := by omega
                  subst hke
                  exact stepAt_tensorCopy_34 w p x
                · have hke : k = 35 := by omega
                  subst hke
                  exact stepAt_tensorCopy_35 w p x
            · rcases Nat.lt_or_ge k 38 with h38 | h38
              · rcases Nat.lt_or_ge k 37 with h37 | h37
                · have hke : k = 36 := by omega
                  subst hke
                  exact stepAt_tensorCopy_36 w p x
                · have hke : k = 37 := by omega
                  subst hke
                  exact stepAt_tensorCopy_37 w p x
              · rcases Nat.lt_or_ge k 39 with h39 | h39
                · have hke : k = 38 := by omega
                  subst hke
                  exact stepAt_tensorCopy_38 w p x
                · have hke : k = 39 := by omega
                  subst hke
                  exact stepAt_tensorCopy_39 w p x
          · rcases Nat.lt_or_ge k 44 with h44 | h44
            · rcases Nat.lt_or_ge k 42 with h42 | h42
              · rcases Nat.lt_or_ge k 41 with h41 | h41
                · have hke : k = 40 := by omega
                  subst hke
                  exact stepAt_tensorCopy_40 w p x
                · have hke : k = 41 := by omega
                  subst hke
                  exact stepAt_tensorCopy_41 w p x
              · rcases Nat.lt_or_ge k 43 with h43 | h43
                · have hke : k = 42 := by omega
                  subst hke
                  exact stepAt_tensorCopy_42 w p x
                · have hke : k = 43 := by omega
                  subst hke
                  exact stepAt_tensorCopy_43 w p x
            · rcases Nat.lt_or_ge k 46 with h46 | h46
              · rcases Nat.lt_or_ge k 45 with h45 | h45
                · have hke : k = 44 := by omega
                  subst hke
                  exact stepAt_tensorCopy_44 w p x
                · have hke : k = 45 := by omega
                  subst hke
                  exact stepAt_tensorCopy_45 w p x
              · rcases Nat.lt_or_ge k 47 with h47 | h47
                · have hke : k = 46 := by omega
                  subst hke
                  exact stepAt_tensorCopy_46 w p x
                · have hke : k = 47 := by omega
                  subst hke
                  exact stepAt_tensorCopy_47 w p x
        · rcases Nat.lt_or_ge k 56 with h56 | h56
          · rcases Nat.lt_or_ge k 52 with h52 | h52
            · rcases Nat.lt_or_ge k 50 with h50 | h50
              · rcases Nat.lt_or_ge k 49 with h49 | h49
                · have hke : k = 48 := by omega
                  subst hke
                  exact stepAt_tensorCopy_48 w p x
                · have hke : k = 49 := by omega
                  subst hke
                  exact stepAt_tensorCopy_49 w p x
              · rcases Nat.lt_or_ge k 51 with h51 | h51
                · have hke : k = 50 := by omega
                  subst hke
                  exact stepAt_tensorCopy_50 w p x
                · have hke : k = 51 := by omega
                  subst hke
                  exact stepAt_tensorCopy_51 w p x
            · rcases Nat.lt_or_ge k 54 with h54 | h54
              · rcases Nat.lt_or_ge k 53 with h53 | h53
                · have hke : k = 52 := by omega
                  subst hke
                  exact stepAt_tensorCopy_52 w p x
                · have hke : k = 53 := by omega
                  subst hke
                  exact stepAt_tensorCopy_53 w p x
              · rcases Nat.lt_or_ge k 55 with h55 | h55
                · have hke : k = 54 := by omega
                  subst hke
                  exact stepAt_tensorCopy_54 w p x
                · have hke : k = 55 := by omega
                  subst hke
                  exact stepAt_tensorCopy_55 w p x
          · rcases Nat.lt_or_ge k 60 with h60 | h60
            · rcases Nat.lt_or_ge k 58 with h58 | h58
              · rcases Nat.lt_or_ge k 57 with h57 | h57
                · have hke : k = 56 := by omega
                  subst hke
                  exact stepAt_tensorCopy_56 w p x
                · have hke : k = 57 := by omega
                  subst hke
                  exact stepAt_tensorCopy_57 w p x
              · rcases Nat.lt_or_ge k 59 with h59 | h59
                · have hke : k = 58 := by omega
                  subst hke
                  exact stepAt_tensorCopy_58 w p x
                · have hke : k = 59 := by omega
                  subst hke
                  exact stepAt_tensorCopy_59 w p x
            · rcases Nat.lt_or_ge k 62 with h62 | h62
              · rcases Nat.lt_or_ge k 61 with h61 | h61
                · have hke : k = 60 := by omega
                  subst hke
                  exact stepAt_tensorCopy_60 w p x
                · have hke : k = 61 := by omega
                  subst hke
                  exact stepAt_tensorCopy_61 w p x
              · rcases Nat.lt_or_ge k 63 with h63 | h63
                · have hke : k = 62 := by omega
                  subst hke
                  exact stepAt_tensorCopy_62 w p x
                · have hke : k = 63 := by omega
                  subst hke
                  exact stepAt_tensorCopy_63 w p x
    · rcases Nat.lt_or_ge k 96 with h96 | h96
      · rcases Nat.lt_or_ge k 80 with h80 | h80
        · rcases Nat.lt_or_ge k 72 with h72 | h72
          · rcases Nat.lt_or_ge k 68 with h68 | h68
            · rcases Nat.lt_or_ge k 66 with h66 | h66
              · rcases Nat.lt_or_ge k 65 with h65 | h65
                · have hke : k = 64 := by omega
                  subst hke
                  exact stepAt_tensorCopy_64 w p x
                · have hke : k = 65 := by omega
                  subst hke
                  exact stepAt_tensorCopy_65 w p x
              · rcases Nat.lt_or_ge k 67 with h67 | h67
                · have hke : k = 66 := by omega
                  subst hke
                  exact stepAt_tensorCopy_66 w p x
                · have hke : k = 67 := by omega
                  subst hke
                  exact stepAt_tensorCopy_67 w p x
            · rcases Nat.lt_or_ge k 70 with h70 | h70
              · rcases Nat.lt_or_ge k 69 with h69 | h69
                · have hke : k = 68 := by omega
                  subst hke
                  exact stepAt_tensorCopy_68 w p x
                · have hke : k = 69 := by omega
                  subst hke
                  exact stepAt_tensorCopy_69 w p x
              · rcases Nat.lt_or_ge k 71 with h71 | h71
                · have hke : k = 70 := by omega
                  subst hke
                  exact stepAt_tensorCopy_70 w p x
                · have hke : k = 71 := by omega
                  subst hke
                  exact stepAt_tensorCopy_71 w p x
          · rcases Nat.lt_or_ge k 76 with h76 | h76
            · rcases Nat.lt_or_ge k 74 with h74 | h74
              · rcases Nat.lt_or_ge k 73 with h73 | h73
                · have hke : k = 72 := by omega
                  subst hke
                  exact stepAt_tensorCopy_72 w p x
                · have hke : k = 73 := by omega
                  subst hke
                  exact stepAt_tensorCopy_73 w p x
              · rcases Nat.lt_or_ge k 75 with h75 | h75
                · have hke : k = 74 := by omega
                  subst hke
                  exact stepAt_tensorCopy_74 w p x
                · have hke : k = 75 := by omega
                  subst hke
                  exact stepAt_tensorCopy_75 w p x
            · rcases Nat.lt_or_ge k 78 with h78 | h78
              · rcases Nat.lt_or_ge k 77 with h77 | h77
                · have hke : k = 76 := by omega
                  subst hke
                  exact stepAt_tensorCopy_76 w p x
                · have hke : k = 77 := by omega
                  subst hke
                  exact stepAt_tensorCopy_77 w p x
              · rcases Nat.lt_or_ge k 79 with h79 | h79
                · have hke : k = 78 := by omega
                  subst hke
                  exact stepAt_tensorCopy_78 w p x
                · have hke : k = 79 := by omega
                  subst hke
                  exact stepAt_tensorCopy_79 w p x
        · rcases Nat.lt_or_ge k 88 with h88 | h88
          · rcases Nat.lt_or_ge k 84 with h84 | h84
            · rcases Nat.lt_or_ge k 82 with h82 | h82
              · rcases Nat.lt_or_ge k 81 with h81 | h81
                · have hke : k = 80 := by omega
                  subst hke
                  exact stepAt_tensorCopy_80 w p x
                · have hke : k = 81 := by omega
                  subst hke
                  exact stepAt_tensorCopy_81 w p x
              · rcases Nat.lt_or_ge k 83 with h83 | h83
                · have hke : k = 82 := by omega
                  subst hke
                  exact stepAt_tensorCopy_82 w p x
                · have hke : k = 83 := by omega
                  subst hke
                  exact stepAt_tensorCopy_83 w p x
            · rcases Nat.lt_or_ge k 86 with h86 | h86
              · rcases Nat.lt_or_ge k 85 with h85 | h85
                · have hke : k = 84 := by omega
                  subst hke
                  exact stepAt_tensorCopy_84 w p x
                · have hke : k = 85 := by omega
                  subst hke
                  exact stepAt_tensorCopy_85 w p x
              · rcases Nat.lt_or_ge k 87 with h87 | h87
                · have hke : k = 86 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_86_step
                · have hke : k = 87 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_87_step
          · rcases Nat.lt_or_ge k 92 with h92 | h92
            · rcases Nat.lt_or_ge k 90 with h90 | h90
              · rcases Nat.lt_or_ge k 89 with h89 | h89
                · have hke : k = 88 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_88_step
                · have hke : k = 89 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_89_step
              · rcases Nat.lt_or_ge k 91 with h91 | h91
                · have hke : k = 90 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_90_step
                · have hke : k = 91 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_91_step
            · rcases Nat.lt_or_ge k 94 with h94 | h94
              · rcases Nat.lt_or_ge k 93 with h93 | h93
                · have hke : k = 92 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_92_step
                · have hke : k = 93 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_93_step
              · rcases Nat.lt_or_ge k 95 with h95 | h95
                · have hke : k = 94 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_94_step
                · have hke : k = 95 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_95_step
      · rcases Nat.lt_or_ge k 112 with h112 | h112
        · rcases Nat.lt_or_ge k 104 with h104 | h104
          · rcases Nat.lt_or_ge k 100 with h100 | h100
            · rcases Nat.lt_or_ge k 98 with h98 | h98
              · rcases Nat.lt_or_ge k 97 with h97 | h97
                · have hke : k = 96 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_96_step
                · have hke : k = 97 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_97_step
              · rcases Nat.lt_or_ge k 99 with h99 | h99
                · have hke : k = 98 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_98_step
                · have hke : k = 99 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_99_step
            · rcases Nat.lt_or_ge k 102 with h102 | h102
              · rcases Nat.lt_or_ge k 101 with h101 | h101
                · have hke : k = 100 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_100_step
                · have hke : k = 101 := by omega
                  subst hke
                  exact stepAt_tensorCopy_101 w p x
              · rcases Nat.lt_or_ge k 103 with h103 | h103
                · have hke : k = 102 := by omega
                  subst hke
                  exact stepAt_tensorCopy_102 w p x
                · have hke : k = 103 := by omega
                  subst hke
                  exact stepAt_tensorCopy_103 w p x
          · rcases Nat.lt_or_ge k 108 with h108 | h108
            · rcases Nat.lt_or_ge k 106 with h106 | h106
              · rcases Nat.lt_or_ge k 105 with h105 | h105
                · have hke : k = 104 := by omega
                  subst hke
                  exact stepAt_tensorCopy_104 w p x
                · have hke : k = 105 := by omega
                  subst hke
                  exact stepAt_tensorCopy_105 w p x
              · rcases Nat.lt_or_ge k 107 with h107 | h107
                · have hke : k = 106 := by omega
                  subst hke
                  exact stepAt_tensorCopy_106 w p x
                · have hke : k = 107 := by omega
                  subst hke
                  exact stepAt_tensorCopy_107 w p x
            · rcases Nat.lt_or_ge k 110 with h110 | h110
              · rcases Nat.lt_or_ge k 109 with h109 | h109
                · have hke : k = 108 := by omega
                  subst hke
                  exact stepAt_tensorCopy_108 w p x
                · have hke : k = 109 := by omega
                  subst hke
                  exact stepAt_tensorCopy_109 w p x
              · rcases Nat.lt_or_ge k 111 with h111 | h111
                · have hke : k = 110 := by omega
                  subst hke
                  exact stepAt_tensorCopy_110 w p x
                · have hke : k = 111 := by omega
                  subst hke
                  exact stepAt_tensorCopy_111 w p x
        · rcases Nat.lt_or_ge k 120 with h120 | h120
          · rcases Nat.lt_or_ge k 116 with h116 | h116
            · rcases Nat.lt_or_ge k 114 with h114 | h114
              · rcases Nat.lt_or_ge k 113 with h113 | h113
                · have hke : k = 112 := by omega
                  subst hke
                  exact stepAt_tensorCopy_112 w p x
                · have hke : k = 113 := by omega
                  subst hke
                  exact stepAt_tensorCopy_113 w p x
              · rcases Nat.lt_or_ge k 115 with h115 | h115
                · have hke : k = 114 := by omega
                  subst hke
                  exact stepAt_tensorCopy_114 w p x
                · have hke : k = 115 := by omega
                  subst hke
                  exact stepAt_tensorCopy_115 w p x
            · rcases Nat.lt_or_ge k 118 with h118 | h118
              · rcases Nat.lt_or_ge k 117 with h117 | h117
                · have hke : k = 116 := by omega
                  subst hke
                  exact stepAt_tensorCopy_116 w p x
                · have hke : k = 117 := by omega
                  subst hke
                  exact stepAt_tensorCopy_117 w p x
              · rcases Nat.lt_or_ge k 119 with h119 | h119
                · have hke : k = 118 := by omega
                  subst hke
                  exact stepAt_tensorCopy_118 w p x
                · have hke : k = 119 := by omega
                  subst hke
                  exact stepAt_tensorCopy_119 w p x
          · rcases Nat.lt_or_ge k 124 with h124 | h124
            · rcases Nat.lt_or_ge k 122 with h122 | h122
              · rcases Nat.lt_or_ge k 121 with h121 | h121
                · have hke : k = 120 := by omega
                  subst hke
                  exact stepAt_tensorCopy_120 w p x
                · have hke : k = 121 := by omega
                  subst hke
                  exact stepAt_tensorCopy_121 w p x
              · rcases Nat.lt_or_ge k 123 with h123 | h123
                · have hke : k = 122 := by omega
                  subst hke
                  exact stepAt_tensorCopy_122 w p x
                · have hke : k = 123 := by omega
                  subst hke
                  exact stepAt_tensorCopy_123 w p x
            · rcases Nat.lt_or_ge k 126 with h126 | h126
              · rcases Nat.lt_or_ge k 125 with h125 | h125
                · have hke : k = 124 := by omega
                  subst hke
                  exact stepAt_tensorCopy_124 w p x
                · have hke : k = 125 := by omega
                  subst hke
                  exact stepAt_tensorCopy_125 w p x
              · rcases Nat.lt_or_ge k 127 with h127 | h127
                · have hke : k = 126 := by omega
                  subst hke
                  exact stepAt_tensorCopy_126 w p x
                · rcases Nat.lt_or_ge k 128 with h128 | h128
                  · have hke : k = 127 := by omega
                    subst hke
                    exact stepAt_tensorCopy_127 w p x
                  · have hke : k = 128 := by omega
                    subst hke
                    exact stepAt_tensorCopy_128 w p x
  · rcases Nat.lt_or_ge k 193 with h193 | h193
    · rcases Nat.lt_or_ge k 161 with h161 | h161
      · rcases Nat.lt_or_ge k 145 with h145 | h145
        · rcases Nat.lt_or_ge k 137 with h137 | h137
          · rcases Nat.lt_or_ge k 133 with h133 | h133
            · rcases Nat.lt_or_ge k 131 with h131 | h131
              · rcases Nat.lt_or_ge k 130 with h130 | h130
                · have hke : k = 129 := by omega
                  subst hke
                  exact stepAt_tensorCopy_129 w p x
                · have hke : k = 130 := by omega
                  subst hke
                  exact stepAt_tensorCopy_130 w p x
              · rcases Nat.lt_or_ge k 132 with h132 | h132
                · have hke : k = 131 := by omega
                  subst hke
                  exact stepAt_tensorCopy_131 w p x
                · have hke : k = 132 := by omega
                  subst hke
                  exact stepAt_tensorCopy_132 w p x
            · rcases Nat.lt_or_ge k 135 with h135 | h135
              · rcases Nat.lt_or_ge k 134 with h134 | h134
                · have hke : k = 133 := by omega
                  subst hke
                  exact stepAt_tensorCopy_133 w p x
                · have hke : k = 134 := by omega
                  subst hke
                  exact stepAt_tensorCopy_134 w p x
              · rcases Nat.lt_or_ge k 136 with h136 | h136
                · have hke : k = 135 := by omega
                  subst hke
                  exact stepAt_tensorCopy_135 w p x
                · have hke : k = 136 := by omega
                  subst hke
                  exact stepAt_tensorCopy_136 w p x
          · rcases Nat.lt_or_ge k 141 with h141 | h141
            · rcases Nat.lt_or_ge k 139 with h139 | h139
              · rcases Nat.lt_or_ge k 138 with h138 | h138
                · have hke : k = 137 := by omega
                  subst hke
                  exact stepAt_tensorCopy_137 w p x
                · have hke : k = 138 := by omega
                  subst hke
                  exact stepAt_tensorCopy_138 w p x
              · rcases Nat.lt_or_ge k 140 with h140 | h140
                · have hke : k = 139 := by omega
                  subst hke
                  exact stepAt_tensorCopy_139 w p x
                · have hke : k = 140 := by omega
                  subst hke
                  exact stepAt_tensorCopy_140 w p x
            · rcases Nat.lt_or_ge k 143 with h143 | h143
              · rcases Nat.lt_or_ge k 142 with h142 | h142
                · have hke : k = 141 := by omega
                  subst hke
                  exact stepAt_tensorCopy_141 w p x
                · have hke : k = 142 := by omega
                  subst hke
                  exact stepAt_tensorCopy_142 w p x
              · rcases Nat.lt_or_ge k 144 with h144 | h144
                · have hke : k = 143 := by omega
                  subst hke
                  exact stepAt_tensorCopy_143 w p x
                · have hke : k = 144 := by omega
                  subst hke
                  exact stepAt_tensorCopy_144 w p x
        · rcases Nat.lt_or_ge k 153 with h153 | h153
          · rcases Nat.lt_or_ge k 149 with h149 | h149
            · rcases Nat.lt_or_ge k 147 with h147 | h147
              · rcases Nat.lt_or_ge k 146 with h146 | h146
                · have hke : k = 145 := by omega
                  subst hke
                  exact stepAt_tensorCopy_145 w p x
                · have hke : k = 146 := by omega
                  subst hke
                  exact stepAt_tensorCopy_146 w p x
              · rcases Nat.lt_or_ge k 148 with h148 | h148
                · have hke : k = 147 := by omega
                  subst hke
                  exact stepAt_tensorCopy_147 w p x
                · have hke : k = 148 := by omega
                  subst hke
                  exact stepAt_tensorCopy_148 w p x
            · rcases Nat.lt_or_ge k 151 with h151 | h151
              · rcases Nat.lt_or_ge k 150 with h150 | h150
                · have hke : k = 149 := by omega
                  subst hke
                  exact stepAt_tensorCopy_149 w p x
                · have hke : k = 150 := by omega
                  subst hke
                  exact stepAt_tensorCopy_150 w p x
              · rcases Nat.lt_or_ge k 152 with h152 | h152
                · have hke : k = 151 := by omega
                  subst hke
                  exact stepAt_tensorCopy_151 w p x
                · have hke : k = 152 := by omega
                  subst hke
                  exact stepAt_tensorCopy_152 w p x
          · rcases Nat.lt_or_ge k 157 with h157 | h157
            · rcases Nat.lt_or_ge k 155 with h155 | h155
              · rcases Nat.lt_or_ge k 154 with h154 | h154
                · have hke : k = 153 := by omega
                  subst hke
                  exact stepAt_tensorCopy_153 w p x
                · have hke : k = 154 := by omega
                  subst hke
                  exact stepAt_tensorCopy_154 w p x
              · rcases Nat.lt_or_ge k 156 with h156 | h156
                · have hke : k = 155 := by omega
                  subst hke
                  exact stepAt_tensorCopy_155 w p x
                · have hke : k = 156 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_156_step
            · rcases Nat.lt_or_ge k 159 with h159 | h159
              · rcases Nat.lt_or_ge k 158 with h158 | h158
                · have hke : k = 157 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_157_step
                · have hke : k = 158 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_158_step
              · rcases Nat.lt_or_ge k 160 with h160 | h160
                · have hke : k = 159 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_159_step
                · have hke : k = 160 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_160_step
      · rcases Nat.lt_or_ge k 177 with h177 | h177
        · rcases Nat.lt_or_ge k 169 with h169 | h169
          · rcases Nat.lt_or_ge k 165 with h165 | h165
            · rcases Nat.lt_or_ge k 163 with h163 | h163
              · rcases Nat.lt_or_ge k 162 with h162 | h162
                · have hke : k = 161 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_161_step
                · have hke : k = 162 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_162_step
              · rcases Nat.lt_or_ge k 164 with h164 | h164
                · have hke : k = 163 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_163_step
                · have hke : k = 164 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_164_step
            · rcases Nat.lt_or_ge k 167 with h167 | h167
              · rcases Nat.lt_or_ge k 166 with h166 | h166
                · have hke : k = 165 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_165_step
                · have hke : k = 166 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_166_step
              · rcases Nat.lt_or_ge k 168 with h168 | h168
                · have hke : k = 167 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_167_step
                · have hke : k = 168 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_168_step
          · rcases Nat.lt_or_ge k 173 with h173 | h173
            · rcases Nat.lt_or_ge k 171 with h171 | h171
              · rcases Nat.lt_or_ge k 170 with h170 | h170
                · have hke : k = 169 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_169_step
                · have hke : k = 170 := by omega
                  subst hke
                  exact Ref.flowStepAt Ref.Producer.copy_170_step
              · rcases Nat.lt_or_ge k 172 with h172 | h172
                · have hke : k = 171 := by omega
                  subst hke
                  exact stepAt_tensorCopy_171 w p x
                · have hke : k = 172 := by omega
                  subst hke
                  exact stepAt_tensorCopy_172 w p x
            · rcases Nat.lt_or_ge k 175 with h175 | h175
              · rcases Nat.lt_or_ge k 174 with h174 | h174
                · have hke : k = 173 := by omega
                  subst hke
                  exact stepAt_tensorCopy_173 w p x
                · have hke : k = 174 := by omega
                  subst hke
                  exact stepAt_tensorCopy_174 w p x
              · rcases Nat.lt_or_ge k 176 with h176 | h176
                · have hke : k = 175 := by omega
                  subst hke
                  exact stepAt_tensorCopy_175 w p x
                · have hke : k = 176 := by omega
                  subst hke
                  exact stepAt_tensorCopy_176 w p x
        · rcases Nat.lt_or_ge k 185 with h185 | h185
          · rcases Nat.lt_or_ge k 181 with h181 | h181
            · rcases Nat.lt_or_ge k 179 with h179 | h179
              · rcases Nat.lt_or_ge k 178 with h178 | h178
                · have hke : k = 177 := by omega
                  subst hke
                  exact stepAt_tensorCopy_177 w p x
                · have hke : k = 178 := by omega
                  subst hke
                  exact stepAt_tensorCopy_178 w p x
              · rcases Nat.lt_or_ge k 180 with h180 | h180
                · have hke : k = 179 := by omega
                  subst hke
                  exact stepAt_tensorCopy_179 w p x
                · have hke : k = 180 := by omega
                  subst hke
                  exact stepAt_tensorCopy_180 w p x
            · rcases Nat.lt_or_ge k 183 with h183 | h183
              · rcases Nat.lt_or_ge k 182 with h182 | h182
                · have hke : k = 181 := by omega
                  subst hke
                  exact stepAt_tensorCopy_181 w p x
                · have hke : k = 182 := by omega
                  subst hke
                  exact stepAt_tensorCopy_182 w p x
              · rcases Nat.lt_or_ge k 184 with h184 | h184
                · have hke : k = 183 := by omega
                  subst hke
                  exact stepAt_tensorCopy_183 w p x
                · have hke : k = 184 := by omega
                  subst hke
                  exact stepAt_tensorCopy_184 w p x
          · rcases Nat.lt_or_ge k 189 with h189 | h189
            · rcases Nat.lt_or_ge k 187 with h187 | h187
              · rcases Nat.lt_or_ge k 186 with h186 | h186
                · have hke : k = 185 := by omega
                  subst hke
                  exact stepAt_tensorCopy_185 w p x
                · have hke : k = 186 := by omega
                  subst hke
                  exact stepAt_tensorCopy_186 w p x
              · rcases Nat.lt_or_ge k 188 with h188 | h188
                · have hke : k = 187 := by omega
                  subst hke
                  exact stepAt_tensorCopy_187 w p x
                · have hke : k = 188 := by omega
                  subst hke
                  exact stepAt_tensorCopy_188 w p x
            · rcases Nat.lt_or_ge k 191 with h191 | h191
              · rcases Nat.lt_or_ge k 190 with h190 | h190
                · have hke : k = 189 := by omega
                  subst hke
                  exact stepAt_tensorCopy_189 w p x
                · have hke : k = 190 := by omega
                  subst hke
                  exact stepAt_tensorCopy_190 w p x
              · rcases Nat.lt_or_ge k 192 with h192 | h192
                · have hke : k = 191 := by omega
                  subst hke
                  exact stepAt_tensorCopy_191 w p x
                · have hke : k = 192 := by omega
                  subst hke
                  exact stepAt_tensorCopy_192 w p x
    · rcases Nat.lt_or_ge k 225 with h225 | h225
      · rcases Nat.lt_or_ge k 209 with h209 | h209
        · rcases Nat.lt_or_ge k 201 with h201 | h201
          · rcases Nat.lt_or_ge k 197 with h197 | h197
            · rcases Nat.lt_or_ge k 195 with h195 | h195
              · rcases Nat.lt_or_ge k 194 with h194 | h194
                · have hke : k = 193 := by omega
                  subst hke
                  exact stepAt_tensorCopy_193 w p x
                · have hke : k = 194 := by omega
                  subst hke
                  exact stepAt_tensorCopy_194 w p x
              · rcases Nat.lt_or_ge k 196 with h196 | h196
                · have hke : k = 195 := by omega
                  subst hke
                  exact stepAt_tensorCopy_195 w p x
                · have hke : k = 196 := by omega
                  subst hke
                  exact stepAt_tensorCopy_196 w p x
            · rcases Nat.lt_or_ge k 199 with h199 | h199
              · rcases Nat.lt_or_ge k 198 with h198 | h198
                · have hke : k = 197 := by omega
                  subst hke
                  exact stepAt_tensorCopy_197 w p x
                · have hke : k = 198 := by omega
                  subst hke
                  exact stepAt_tensorCopy_198 w p x
              · rcases Nat.lt_or_ge k 200 with h200 | h200
                · have hke : k = 199 := by omega
                  subst hke
                  exact stepAt_tensorCopy_199 w p x
                · have hke : k = 200 := by omega
                  subst hke
                  exact stepAt_tensorCopy_200 w p x
          · rcases Nat.lt_or_ge k 205 with h205 | h205
            · rcases Nat.lt_or_ge k 203 with h203 | h203
              · rcases Nat.lt_or_ge k 202 with h202 | h202
                · have hke : k = 201 := by omega
                  subst hke
                  exact stepAt_tensorCopy_201 w p x
                · have hke : k = 202 := by omega
                  subst hke
                  exact stepAt_tensorCopy_202 w p x
              · rcases Nat.lt_or_ge k 204 with h204 | h204
                · have hke : k = 203 := by omega
                  subst hke
                  exact stepAt_tensorCopy_203 w p x
                · have hke : k = 204 := by omega
                  subst hke
                  exact stepAt_tensorCopy_204 w p x
            · rcases Nat.lt_or_ge k 207 with h207 | h207
              · rcases Nat.lt_or_ge k 206 with h206 | h206
                · have hke : k = 205 := by omega
                  subst hke
                  exact stepAt_tensorCopy_205 w p x
                · have hke : k = 206 := by omega
                  subst hke
                  exact stepAt_tensorCopy_206 w p x
              · rcases Nat.lt_or_ge k 208 with h208 | h208
                · have hke : k = 207 := by omega
                  subst hke
                  exact stepAt_tensorCopy_207 w p x
                · have hke : k = 208 := by omega
                  subst hke
                  exact stepAt_tensorCopy_208 w p x
        · rcases Nat.lt_or_ge k 217 with h217 | h217
          · rcases Nat.lt_or_ge k 213 with h213 | h213
            · rcases Nat.lt_or_ge k 211 with h211 | h211
              · rcases Nat.lt_or_ge k 210 with h210 | h210
                · have hke : k = 209 := by omega
                  subst hke
                  exact stepAt_tensorCopy_209 w p x
                · have hke : k = 210 := by omega
                  subst hke
                  exact stepAt_tensorCopy_210 w p x
              · rcases Nat.lt_or_ge k 212 with h212 | h212
                · have hke : k = 211 := by omega
                  subst hke
                  exact stepAt_tensorCopy_211 w p x
                · have hke : k = 212 := by omega
                  subst hke
                  exact stepAt_tensorCopy_212 w p x
            · rcases Nat.lt_or_ge k 215 with h215 | h215
              · rcases Nat.lt_or_ge k 214 with h214 | h214
                · have hke : k = 213 := by omega
                  subst hke
                  exact stepAt_tensorCopy_213 w p x
                · have hke : k = 214 := by omega
                  subst hke
                  exact stepAt_tensorCopy_214 w p x
              · rcases Nat.lt_or_ge k 216 with h216 | h216
                · have hke : k = 215 := by omega
                  subst hke
                  exact stepAt_tensorCopy_215 w p x
                · have hke : k = 216 := by omega
                  subst hke
                  exact stepAt_tensorCopy_216 w p x
          · rcases Nat.lt_or_ge k 221 with h221 | h221
            · rcases Nat.lt_or_ge k 219 with h219 | h219
              · rcases Nat.lt_or_ge k 218 with h218 | h218
                · have hke : k = 217 := by omega
                  subst hke
                  exact stepAt_tensorCopy_217 w p x
                · have hke : k = 218 := by omega
                  subst hke
                  exact stepAt_tensorCopy_218 w p x
              · rcases Nat.lt_or_ge k 220 with h220 | h220
                · have hke : k = 219 := by omega
                  subst hke
                  exact stepAt_tensorCopy_219 w p x
                · have hke : k = 220 := by omega
                  subst hke
                  exact stepAt_tensorCopy_220 w p x
            · rcases Nat.lt_or_ge k 223 with h223 | h223
              · rcases Nat.lt_or_ge k 222 with h222 | h222
                · have hke : k = 221 := by omega
                  subst hke
                  exact stepAt_tensorCopy_221 w p x
                · have hke : k = 222 := by omega
                  subst hke
                  exact stepAt_tensorCopy_222 w p x
              · rcases Nat.lt_or_ge k 224 with h224 | h224
                · have hke : k = 223 := by omega
                  subst hke
                  exact stepAt_tensorCopy_223 w p x
                · have hke : k = 224 := by omega
                  subst hke
                  exact stepAt_tensorCopy_224 w p x
      · rcases Nat.lt_or_ge k 241 with h241 | h241
        · rcases Nat.lt_or_ge k 233 with h233 | h233
          · rcases Nat.lt_or_ge k 229 with h229 | h229
            · rcases Nat.lt_or_ge k 227 with h227 | h227
              · rcases Nat.lt_or_ge k 226 with h226 | h226
                · have hke : k = 225 := by omega
                  subst hke
                  exact stepAt_tensorCopy_225 w p x
                · have hke : k = 226 := by omega
                  subst hke
                  exact stepAt_tensorCopy_226 w p x
              · rcases Nat.lt_or_ge k 228 with h228 | h228
                · have hke : k = 227 := by omega
                  subst hke
                  exact stepAt_tensorCopy_227 w p x
                · have hke : k = 228 := by omega
                  subst hke
                  exact stepAt_tensorCopy_228 w p x
            · rcases Nat.lt_or_ge k 231 with h231 | h231
              · rcases Nat.lt_or_ge k 230 with h230 | h230
                · have hke : k = 229 := by omega
                  subst hke
                  exact stepAt_tensorCopy_229 w p x
                · have hke : k = 230 := by omega
                  subst hke
                  exact stepAt_tensorCopy_230 w p x
              · rcases Nat.lt_or_ge k 232 with h232 | h232
                · have hke : k = 231 := by omega
                  subst hke
                  exact stepAt_tensorCopy_231 w p x
                · have hke : k = 232 := by omega
                  subst hke
                  exact stepAt_tensorCopy_232 w p x
          · rcases Nat.lt_or_ge k 237 with h237 | h237
            · rcases Nat.lt_or_ge k 235 with h235 | h235
              · rcases Nat.lt_or_ge k 234 with h234 | h234
                · have hke : k = 233 := by omega
                  subst hke
                  exact stepAt_tensorCopy_233 w p x
                · have hke : k = 234 := by omega
                  subst hke
                  exact stepAt_tensorCopy_234 w p x
              · rcases Nat.lt_or_ge k 236 with h236 | h236
                · have hke : k = 235 := by omega
                  subst hke
                  exact stepAt_tensorCopy_235 w p x
                · have hke : k = 236 := by omega
                  subst hke
                  exact stepAt_tensorCopy_236 w p x
            · rcases Nat.lt_or_ge k 239 with h239 | h239
              · rcases Nat.lt_or_ge k 238 with h238 | h238
                · have hke : k = 237 := by omega
                  subst hke
                  exact stepAt_tensorCopy_237 w p x
                · have hke : k = 238 := by omega
                  subst hke
                  exact stepAt_tensorCopy_238 w p x
              · rcases Nat.lt_or_ge k 240 with h240 | h240
                · have hke : k = 239 := by omega
                  subst hke
                  exact stepAt_tensorCopy_239 w p x
                · have hke : k = 240 := by omega
                  subst hke
                  exact stepAt_tensorCopy_240 w p x
        · rcases Nat.lt_or_ge k 242 with h242 | h242
          · have hke : k = 241 := by omega
            subst hke
            exact stepAt_tensorCopy_241 w p x
          · let j : Fin 16 := ⟨k - 242, by omega⟩
            have hj : (⟨k, hk⟩ : Fin 258) = ⟨242 + j.val, by omega⟩ := by
              apply Fin.ext
              dsimp [j]
              omega
            rw [hj]
            exact Ref.flowStepAt (Ref.Epilogue.tensor_store_step j)

theorem stepAt_mbarWait (hL : Launched L) (j : Fin 10) :
    (codeFrom L g d0).StepAt ⟨.mbarWait j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · rcases Nat.lt_or_ge k 1 with h1 | h1
      · have hke : k = 0 := by omega
        subst hke
        exact stepAt_mbarWait_0 w p x
      · have hke : k = 1 := by omega
        subst hke
        exact stepAt_mbarWait_1 w p x
    · rcases Nat.lt_or_ge k 3 with h3 | h3
      · have hke : k = 2 := by omega
        subst hke
        exact stepAt_mbarWait_2 w p x
      · rcases Nat.lt_or_ge k 4 with h4 | h4
        · have hke : k = 3 := by omega
          subst hke
          exact stepAt_mbarWait_3 w p x hL
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_mbarWait_4 w p x
  · rcases Nat.lt_or_ge k 7 with h7 | h7
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · have hke : k = 5 := by omega
        subst hke
        exact stepAt_mbarWait_5 w p x
      · have hke : k = 6 := by omega
        subst hke
        exact stepAt_mbarWait_6 w p x hL
    · rcases Nat.lt_or_ge k 8 with h8 | h8
      · have hke : k = 7 := by omega
        subst hke
        exact stepAt_mbarWait_7 w p x
      · rcases Nat.lt_or_ge k 9 with h9 | h9
        · have hke : k = 8 := by omega
          subst hke
          exact stepAt_mbarWait_8 w p x
        · have hke : k = 9 := by omega
          subst hke
          exact stepAt_mbarWait_9 w p x hL

theorem stepAt_fenceProxy (hL : Launched L) (j : Fin 4) :
    (codeFrom L g d0).StepAt ⟨.fenceProxy j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · rcases Nat.lt_or_ge k 1 with h1 | h1
    · have hke : k = 0 := by omega
      subst hke
      exact stepAt_fenceProxy_0 w p x hL
    · have hke : k = 1 := by omega
      subst hke
      exact Ref.flowStepAt (Ref.CarryLoad.fence_step L g d0 w p x)
  · rcases Nat.lt_or_ge k 3 with h3 | h3
    · have hke : k = 2 := by omega
      subst hke
      exact stepAt_fenceProxy_2 w p x
    · have hke : k = 3 := by omega
      subst hke
      exact Ref.flowStepAt Ref.Epilogue.fence_step

theorem stepAt_store (hL : Launched L) (j : Fin 146) :
    (codeFrom L g d0).StepAt ⟨.store j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 73 with h73 | h73
  · rcases Nat.lt_or_ge k 36 with h36 | h36
    · rcases Nat.lt_or_ge k 18 with h18 | h18
      · rcases Nat.lt_or_ge k 9 with h9 | h9
        · rcases Nat.lt_or_ge k 4 with h4 | h4
          · rcases Nat.lt_or_ge k 2 with h2 | h2
            · rcases Nat.lt_or_ge k 1 with h1 | h1
              · have hke : k = 0 := by omega
                subst hke
                exact stepAt_store_0 w p x hL
              · have hke : k = 1 := by omega
                subst hke
                exact stepAt_store_1 w p x hL
            · rcases Nat.lt_or_ge k 3 with h3 | h3
              · have hke : k = 2 := by omega
                subst hke
                exact stepAt_store_2 w p x hL
              · have hke : k = 3 := by omega
                subst hke
                exact stepAt_store_3 w p x hL
          · rcases Nat.lt_or_ge k 6 with h6 | h6
            · rcases Nat.lt_or_ge k 5 with h5 | h5
              · have hke : k = 4 := by omega
                subst hke
                exact stepAt_store_4 w p x hL
              · have hke : k = 5 := by omega
                subst hke
                exact stepAt_store_5 w p x hL
            · rcases Nat.lt_or_ge k 7 with h7 | h7
              · have hke : k = 6 := by omega
                subst hke
                exact stepAt_store_6 w p x hL
              · rcases Nat.lt_or_ge k 8 with h8 | h8
                · have hke : k = 7 := by omega
                  subst hke
                  exact stepAt_store_7 w p x hL
                · have hke : k = 8 := by omega
                  subst hke
                  exact stepAt_store_8 w p x hL
        · rcases Nat.lt_or_ge k 13 with h13 | h13
          · rcases Nat.lt_or_ge k 11 with h11 | h11
            · rcases Nat.lt_or_ge k 10 with h10 | h10
              · have hke : k = 9 := by omega
                subst hke
                exact stepAt_store_9 w p x hL
              · have hke : k = 10 := by omega
                subst hke
                exact stepAt_store_10 w p x
            · rcases Nat.lt_or_ge k 12 with h12 | h12
              · have hke : k = 11 := by omega
                subst hke
                exact stepAt_store_11 w p x
              · have hke : k = 12 := by omega
                subst hke
                exact stepAt_store_12 w p x
          · rcases Nat.lt_or_ge k 15 with h15 | h15
            · rcases Nat.lt_or_ge k 14 with h14 | h14
              · have hke : k = 13 := by omega
                subst hke
                exact stepAt_store_13 w p x
              · have hke : k = 14 := by omega
                subst hke
                exact stepAt_store_14 w p x
            · rcases Nat.lt_or_ge k 16 with h16 | h16
              · have hke : k = 15 := by omega
                subst hke
                exact stepAt_store_15 w p x
              · rcases Nat.lt_or_ge k 17 with h17 | h17
                · have hke : k = 16 := by omega
                  subst hke
                  exact stepAt_store_16 w p x
                · have hke : k = 17 := by omega
                  subst hke
                  exact stepAt_store_17 w p x hL
      · rcases Nat.lt_or_ge k 27 with h27 | h27
        · rcases Nat.lt_or_ge k 22 with h22 | h22
          · rcases Nat.lt_or_ge k 20 with h20 | h20
            · rcases Nat.lt_or_ge k 19 with h19 | h19
              · have hke : k = 18 := by omega
                subst hke
                exact stepAt_store_18 w p x hL
              · have hke : k = 19 := by omega
                subst hke
                exact stepAt_store_19 w p x hL
            · rcases Nat.lt_or_ge k 21 with h21 | h21
              · have hke : k = 20 := by omega
                subst hke
                exact stepAt_store_20 w p x hL
              · have hke : k = 21 := by omega
                subst hke
                exact stepAt_store_21 w p x hL
          · rcases Nat.lt_or_ge k 24 with h24 | h24
            · rcases Nat.lt_or_ge k 23 with h23 | h23
              · have hke : k = 22 := by omega
                subst hke
                exact stepAt_store_22 w p x hL
              · have hke : k = 23 := by omega
                subst hke
                exact stepAt_store_23 w p x hL
            · rcases Nat.lt_or_ge k 25 with h25 | h25
              · have hke : k = 24 := by omega
                subst hke
                exact stepAt_store_24 w p x hL
              · rcases Nat.lt_or_ge k 26 with h26 | h26
                · have hke : k = 25 := by omega
                  subst hke
                  exact stepAt_store_25 w p x hL
                · have hke : k = 26 := by omega
                  subst hke
                  exact stepAt_store_26 w p x hL
        · rcases Nat.lt_or_ge k 31 with h31 | h31
          · rcases Nat.lt_or_ge k 29 with h29 | h29
            · rcases Nat.lt_or_ge k 28 with h28 | h28
              · have hke : k = 27 := by omega
                subst hke
                exact stepAt_store_27 w p x hL
              · have hke : k = 28 := by omega
                subst hke
                exact stepAt_store_28 w p x hL
            · rcases Nat.lt_or_ge k 30 with h30 | h30
              · have hke : k = 29 := by omega
                subst hke
                exact stepAt_store_29 w p x hL
              · have hke : k = 30 := by omega
                subst hke
                exact stepAt_store_30 w p x hL
          · rcases Nat.lt_or_ge k 33 with h33 | h33
            · rcases Nat.lt_or_ge k 32 with h32 | h32
              · have hke : k = 31 := by omega
                subst hke
                exact stepAt_store_31 w p x hL
              · have hke : k = 32 := by omega
                subst hke
                exact stepAt_store_32 w p x hL
            · rcases Nat.lt_or_ge k 34 with h34 | h34
              · have hke : k = 33 := by omega
                subst hke
                exact stepAt_store_33 w p x hL
              · rcases Nat.lt_or_ge k 35 with h35 | h35
                · have hke : k = 34 := by omega
                  subst hke
                  exact stepAt_store_34 w p x hL
                · have hke : k = 35 := by omega
                  subst hke
                  exact stepAt_store_35 w p x hL
    · rcases Nat.lt_or_ge k 54 with h54 | h54
      · rcases Nat.lt_or_ge k 45 with h45 | h45
        · rcases Nat.lt_or_ge k 40 with h40 | h40
          · rcases Nat.lt_or_ge k 38 with h38 | h38
            · rcases Nat.lt_or_ge k 37 with h37 | h37
              · have hke : k = 36 := by omega
                subst hke
                exact stepAt_store_36 w p x hL
              · have hke : k = 37 := by omega
                subst hke
                exact stepAt_store_37 w p x hL
            · rcases Nat.lt_or_ge k 39 with h39 | h39
              · have hke : k = 38 := by omega
                subst hke
                exact stepAt_store_38 w p x hL
              · have hke : k = 39 := by omega
                subst hke
                exact stepAt_store_39 w p x hL
          · rcases Nat.lt_or_ge k 42 with h42 | h42
            · rcases Nat.lt_or_ge k 41 with h41 | h41
              · have hke : k = 40 := by omega
                subst hke
                exact stepAt_store_40 w p x hL
              · have hke : k = 41 := by omega
                subst hke
                exact stepAt_store_41 w p x hL
            · rcases Nat.lt_or_ge k 43 with h43 | h43
              · have hke : k = 42 := by omega
                subst hke
                exact stepAt_store_42 w p x hL
              · rcases Nat.lt_or_ge k 44 with h44 | h44
                · have hke : k = 43 := by omega
                  subst hke
                  exact stepAt_store_43 w p x hL
                · have hke : k = 44 := by omega
                  subst hke
                  exact stepAt_store_44 w p x hL
        · rcases Nat.lt_or_ge k 49 with h49 | h49
          · rcases Nat.lt_or_ge k 47 with h47 | h47
            · rcases Nat.lt_or_ge k 46 with h46 | h46
              · have hke : k = 45 := by omega
                subst hke
                exact stepAt_store_45 w p x hL
              · have hke : k = 46 := by omega
                subst hke
                exact stepAt_store_46 w p x hL
            · rcases Nat.lt_or_ge k 48 with h48 | h48
              · have hke : k = 47 := by omega
                subst hke
                exact stepAt_store_47 w p x hL
              · have hke : k = 48 := by omega
                subst hke
                exact stepAt_store_48 w p x hL
          · rcases Nat.lt_or_ge k 51 with h51 | h51
            · rcases Nat.lt_or_ge k 50 with h50 | h50
              · have hke : k = 49 := by omega
                subst hke
                exact stepAt_store_49 w p x hL
              · have hke : k = 50 := by omega
                subst hke
                exact stepAt_store_50 w p x hL
            · rcases Nat.lt_or_ge k 52 with h52 | h52
              · have hke : k = 51 := by omega
                subst hke
                exact stepAt_store_51 w p x hL
              · rcases Nat.lt_or_ge k 53 with h53 | h53
                · have hke : k = 52 := by omega
                  subst hke
                  exact stepAt_store_52 w p x hL
                · have hke : k = 53 := by omega
                  subst hke
                  exact stepAt_store_53 w p x hL
      · rcases Nat.lt_or_ge k 63 with h63 | h63
        · rcases Nat.lt_or_ge k 58 with h58 | h58
          · rcases Nat.lt_or_ge k 56 with h56 | h56
            · rcases Nat.lt_or_ge k 55 with h55 | h55
              · have hke : k = 54 := by omega
                subst hke
                exact stepAt_store_54 w p x hL
              · have hke : k = 55 := by omega
                subst hke
                exact stepAt_store_55 w p x hL
            · rcases Nat.lt_or_ge k 57 with h57 | h57
              · have hke : k = 56 := by omega
                subst hke
                exact stepAt_store_56 w p x hL
              · have hke : k = 57 := by omega
                subst hke
                exact stepAt_store_57 w p x hL
          · rcases Nat.lt_or_ge k 60 with h60 | h60
            · rcases Nat.lt_or_ge k 59 with h59 | h59
              · have hke : k = 58 := by omega
                subst hke
                exact stepAt_store_58 w p x hL
              · have hke : k = 59 := by omega
                subst hke
                exact stepAt_store_59 w p x hL
            · rcases Nat.lt_or_ge k 61 with h61 | h61
              · have hke : k = 60 := by omega
                subst hke
                exact stepAt_store_60 w p x hL
              · rcases Nat.lt_or_ge k 62 with h62 | h62
                · have hke : k = 61 := by omega
                  subst hke
                  exact stepAt_store_61 w p x hL
                · have hke : k = 62 := by omega
                  subst hke
                  exact stepAt_store_62 w p x hL
        · rcases Nat.lt_or_ge k 68 with h68 | h68
          · rcases Nat.lt_or_ge k 65 with h65 | h65
            · rcases Nat.lt_or_ge k 64 with h64 | h64
              · have hke : k = 63 := by omega
                subst hke
                exact stepAt_store_63 w p x hL
              · have hke : k = 64 := by omega
                subst hke
                exact stepAt_store_64 w p x hL
            · rcases Nat.lt_or_ge k 66 with h66 | h66
              · have hke : k = 65 := by omega
                subst hke
                exact stepAt_store_65 w p x hL
              · rcases Nat.lt_or_ge k 67 with h67 | h67
                · have hke : k = 66 := by omega
                  subst hke
                  exact stepAt_store_66 w p x hL
                · have hke : k = 67 := by omega
                  subst hke
                  exact stepAt_store_67 w p x hL
          · rcases Nat.lt_or_ge k 70 with h70 | h70
            · rcases Nat.lt_or_ge k 69 with h69 | h69
              · have hke : k = 68 := by omega
                subst hke
                exact stepAt_store_68 w p x hL
              · have hke : k = 69 := by omega
                subst hke
                exact stepAt_store_69 w p x hL
            · rcases Nat.lt_or_ge k 71 with h71 | h71
              · have hke : k = 70 := by omega
                subst hke
                exact stepAt_store_70 w p x hL
              · rcases Nat.lt_or_ge k 72 with h72 | h72
                · have hke : k = 71 := by omega
                  subst hke
                  exact stepAt_store_71 w p x hL
                · have hke : k = 72 := by omega
                  subst hke
                  exact stepAt_store_72 w p x hL
  · rcases Nat.lt_or_ge k 109 with h109 | h109
    · rcases Nat.lt_or_ge k 91 with h91 | h91
      · rcases Nat.lt_or_ge k 82 with h82 | h82
        · rcases Nat.lt_or_ge k 77 with h77 | h77
          · rcases Nat.lt_or_ge k 75 with h75 | h75
            · rcases Nat.lt_or_ge k 74 with h74 | h74
              · have hke : k = 73 := by omega
                subst hke
                exact stepAt_store_73 w p x hL
              · have hke : k = 74 := by omega
                subst hke
                exact stepAt_store_74 w p x hL
            · rcases Nat.lt_or_ge k 76 with h76 | h76
              · have hke : k = 75 := by omega
                subst hke
                exact stepAt_store_75 w p x hL
              · have hke : k = 76 := by omega
                subst hke
                exact stepAt_store_76 w p x hL
          · rcases Nat.lt_or_ge k 79 with h79 | h79
            · rcases Nat.lt_or_ge k 78 with h78 | h78
              · have hke : k = 77 := by omega
                subst hke
                exact stepAt_store_77 w p x hL
              · have hke : k = 78 := by omega
                subst hke
                exact stepAt_store_78 w p x hL
            · rcases Nat.lt_or_ge k 80 with h80 | h80
              · have hke : k = 79 := by omega
                subst hke
                exact stepAt_store_79 w p x hL
              · rcases Nat.lt_or_ge k 81 with h81 | h81
                · have hke : k = 80 := by omega
                  subst hke
                  exact stepAt_store_80 w p x hL
                · have hke : k = 81 := by omega
                  subst hke
                  exact stepAt_store_81 w p x hL
        · rcases Nat.lt_or_ge k 86 with h86 | h86
          · rcases Nat.lt_or_ge k 84 with h84 | h84
            · rcases Nat.lt_or_ge k 83 with h83 | h83
              · have hke : k = 82 := by omega
                subst hke
                exact stepAt_store_82 w p x hL
              · have hke : k = 83 := by omega
                subst hke
                exact stepAt_store_83 w p x hL
            · rcases Nat.lt_or_ge k 85 with h85 | h85
              · have hke : k = 84 := by omega
                subst hke
                exact stepAt_store_84 w p x hL
              · have hke : k = 85 := by omega
                subst hke
                exact stepAt_store_85 w p x hL
          · rcases Nat.lt_or_ge k 88 with h88 | h88
            · rcases Nat.lt_or_ge k 87 with h87 | h87
              · have hke : k = 86 := by omega
                subst hke
                exact stepAt_store_86 w p x hL
              · have hke : k = 87 := by omega
                subst hke
                exact stepAt_store_87 w p x hL
            · rcases Nat.lt_or_ge k 89 with h89 | h89
              · have hke : k = 88 := by omega
                subst hke
                exact stepAt_store_88 w p x hL
              · rcases Nat.lt_or_ge k 90 with h90 | h90
                · have hke : k = 89 := by omega
                  subst hke
                  exact stepAt_store_89 w p x hL
                · have hke : k = 90 := by omega
                  subst hke
                  exact stepAt_store_90 w p x hL
      · rcases Nat.lt_or_ge k 100 with h100 | h100
        · rcases Nat.lt_or_ge k 95 with h95 | h95
          · rcases Nat.lt_or_ge k 93 with h93 | h93
            · rcases Nat.lt_or_ge k 92 with h92 | h92
              · have hke : k = 91 := by omega
                subst hke
                exact stepAt_store_91 w p x hL
              · have hke : k = 92 := by omega
                subst hke
                exact stepAt_store_92 w p x hL
            · rcases Nat.lt_or_ge k 94 with h94 | h94
              · have hke : k = 93 := by omega
                subst hke
                exact stepAt_store_93 w p x hL
              · have hke : k = 94 := by omega
                subst hke
                exact stepAt_store_94 w p x hL
          · rcases Nat.lt_or_ge k 97 with h97 | h97
            · rcases Nat.lt_or_ge k 96 with h96 | h96
              · have hke : k = 95 := by omega
                subst hke
                exact stepAt_store_95 w p x hL
              · have hke : k = 96 := by omega
                subst hke
                exact stepAt_store_96 w p x hL
            · rcases Nat.lt_or_ge k 98 with h98 | h98
              · have hke : k = 97 := by omega
                subst hke
                exact stepAt_store_97 w p x hL
              · rcases Nat.lt_or_ge k 99 with h99 | h99
                · have hke : k = 98 := by omega
                  subst hke
                  exact stepAt_store_98 w p x hL
                · have hke : k = 99 := by omega
                  subst hke
                  exact stepAt_store_99 w p x hL
        · rcases Nat.lt_or_ge k 104 with h104 | h104
          · rcases Nat.lt_or_ge k 102 with h102 | h102
            · rcases Nat.lt_or_ge k 101 with h101 | h101
              · have hke : k = 100 := by omega
                subst hke
                exact stepAt_store_100 w p x hL
              · have hke : k = 101 := by omega
                subst hke
                exact stepAt_store_101 w p x hL
            · rcases Nat.lt_or_ge k 103 with h103 | h103
              · have hke : k = 102 := by omega
                subst hke
                exact stepAt_store_102 w p x hL
              · have hke : k = 103 := by omega
                subst hke
                exact stepAt_store_103 w p x hL
          · rcases Nat.lt_or_ge k 106 with h106 | h106
            · rcases Nat.lt_or_ge k 105 with h105 | h105
              · have hke : k = 104 := by omega
                subst hke
                exact stepAt_store_104 w p x hL
              · have hke : k = 105 := by omega
                subst hke
                exact stepAt_store_105 w p x hL
            · rcases Nat.lt_or_ge k 107 with h107 | h107
              · have hke : k = 106 := by omega
                subst hke
                exact stepAt_store_106 w p x hL
              · rcases Nat.lt_or_ge k 108 with h108 | h108
                · have hke : k = 107 := by omega
                  subst hke
                  exact stepAt_store_107 w p x hL
                · have hke : k = 108 := by omega
                  subst hke
                  exact stepAt_store_108 w p x hL
    · rcases Nat.lt_or_ge k 127 with h127 | h127
      · rcases Nat.lt_or_ge k 118 with h118 | h118
        · rcases Nat.lt_or_ge k 113 with h113 | h113
          · rcases Nat.lt_or_ge k 111 with h111 | h111
            · rcases Nat.lt_or_ge k 110 with h110 | h110
              · have hke : k = 109 := by omega
                subst hke
                exact stepAt_store_109 w p x hL
              · have hke : k = 110 := by omega
                subst hke
                exact stepAt_store_110 w p x hL
            · rcases Nat.lt_or_ge k 112 with h112 | h112
              · have hke : k = 111 := by omega
                subst hke
                exact stepAt_store_111 w p x hL
              · have hke : k = 112 := by omega
                subst hke
                exact stepAt_store_112 w p x hL
          · rcases Nat.lt_or_ge k 115 with h115 | h115
            · rcases Nat.lt_or_ge k 114 with h114 | h114
              · have hke : k = 113 := by omega
                subst hke
                exact stepAt_store_113 w p x hL
              · have hke : k = 114 := by omega
                subst hke
                exact stepAt_store_114 w p x hL
            · rcases Nat.lt_or_ge k 116 with h116 | h116
              · have hke : k = 115 := by omega
                subst hke
                exact stepAt_store_115 w p x hL
              · rcases Nat.lt_or_ge k 117 with h117 | h117
                · have hke : k = 116 := by omega
                  subst hke
                  exact stepAt_store_116 w p x hL
                · have hke : k = 117 := by omega
                  subst hke
                  exact stepAt_store_117 w p x hL
        · rcases Nat.lt_or_ge k 122 with h122 | h122
          · rcases Nat.lt_or_ge k 120 with h120 | h120
            · rcases Nat.lt_or_ge k 119 with h119 | h119
              · have hke : k = 118 := by omega
                subst hke
                exact stepAt_store_118 w p x hL
              · have hke : k = 119 := by omega
                subst hke
                exact stepAt_store_119 w p x hL
            · rcases Nat.lt_or_ge k 121 with h121 | h121
              · have hke : k = 120 := by omega
                subst hke
                exact stepAt_store_120 w p x hL
              · have hke : k = 121 := by omega
                subst hke
                exact stepAt_store_121 w p x hL
          · rcases Nat.lt_or_ge k 124 with h124 | h124
            · rcases Nat.lt_or_ge k 123 with h123 | h123
              · have hke : k = 122 := by omega
                subst hke
                exact stepAt_store_122 w p x hL
              · have hke : k = 123 := by omega
                subst hke
                exact stepAt_store_123 w p x hL
            · rcases Nat.lt_or_ge k 125 with h125 | h125
              · have hke : k = 124 := by omega
                subst hke
                exact stepAt_store_124 w p x hL
              · rcases Nat.lt_or_ge k 126 with h126 | h126
                · have hke : k = 125 := by omega
                  subst hke
                  exact stepAt_store_125 w p x hL
                · have hke : k = 126 := by omega
                  subst hke
                  exact stepAt_store_126 w p x hL
      · rcases Nat.lt_or_ge k 136 with h136 | h136
        · rcases Nat.lt_or_ge k 131 with h131 | h131
          · rcases Nat.lt_or_ge k 129 with h129 | h129
            · rcases Nat.lt_or_ge k 128 with h128 | h128
              · have hke : k = 127 := by omega
                subst hke
                exact stepAt_store_127 w p x hL
              · have hke : k = 128 := by omega
                subst hke
                exact stepAt_store_128 w p x hL
            · rcases Nat.lt_or_ge k 130 with h130 | h130
              · have hke : k = 129 := by omega
                subst hke
                exact stepAt_store_129 w p x hL
              · have hke : k = 130 := by omega
                subst hke
                exact stepAt_store_130 w p x hL
          · rcases Nat.lt_or_ge k 133 with h133 | h133
            · rcases Nat.lt_or_ge k 132 with h132 | h132
              · have hke : k = 131 := by omega
                subst hke
                exact stepAt_store_131 w p x hL
              · have hke : k = 132 := by omega
                subst hke
                exact stepAt_store_132 w p x hL
            · rcases Nat.lt_or_ge k 134 with h134 | h134
              · have hke : k = 133 := by omega
                subst hke
                exact stepAt_store_133 w p x hL
              · rcases Nat.lt_or_ge k 135 with h135 | h135
                · have hke : k = 134 := by omega
                  subst hke
                  exact stepAt_store_134 w p x hL
                · have hke : k = 135 := by omega
                  subst hke
                  exact stepAt_store_135 w p x hL
        · rcases Nat.lt_or_ge k 141 with h141 | h141
          · rcases Nat.lt_or_ge k 138 with h138 | h138
            · rcases Nat.lt_or_ge k 137 with h137 | h137
              · have hke : k = 136 := by omega
                subst hke
                exact stepAt_store_136 w p x hL
              · have hke : k = 137 := by omega
                subst hke
                exact stepAt_store_137 w p x hL
            · rcases Nat.lt_or_ge k 139 with h139 | h139
              · have hke : k = 138 := by omega
                subst hke
                exact stepAt_store_138 w p x hL
              · rcases Nat.lt_or_ge k 140 with h140 | h140
                · have hke : k = 139 := by omega
                  subst hke
                  exact stepAt_store_139 w p x hL
                · have hke : k = 140 := by omega
                  subst hke
                  exact stepAt_store_140 w p x hL
          · rcases Nat.lt_or_ge k 143 with h143 | h143
            · rcases Nat.lt_or_ge k 142 with h142 | h142
              · have hke : k = 141 := by omega
                subst hke
                exact stepAt_store_141 w p x hL
              · have hke : k = 142 := by omega
                subst hke
                exact stepAt_store_142 w p x hL
            · rcases Nat.lt_or_ge k 144 with h144 | h144
              · have hke : k = 143 := by omega
                subst hke
                exact stepAt_store_143 w p x hL
              · rcases Nat.lt_or_ge k 145 with h145 | h145
                · have hke : k = 144 := by omega
                  subst hke
                  exact stepAt_store_144 w p x hL
                · have hke : k = 145 := by omega
                  subst hke
                  exact stepAt_store_145 w p x

theorem stepAt_trap (j : Fin 14) :
    (codeFrom L g d0).StepAt ⟨.trap j, w, p, x⟩ :=
  Ref.flowStepAt (Ref.trap_step L g d0 w p x j)

theorem stepAt_matrixLoad (hL : Launched L) (j : Fin 44) :
    (codeFrom L g d0).StepAt ⟨.matrixLoad j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 22 with h22 | h22
  · rcases Nat.lt_or_ge k 11 with h11 | h11
    · rcases Nat.lt_or_ge k 5 with h5 | h5
      · rcases Nat.lt_or_ge k 2 with h2 | h2
        · rcases Nat.lt_or_ge k 1 with h1 | h1
          · have hke : k = 0 := by omega
            subst hke
            exact stepAt_matrixLoad_0 w p x
          · have hke : k = 1 := by omega
            subst hke
            exact stepAt_matrixLoad_1 w p x
        · rcases Nat.lt_or_ge k 3 with h3 | h3
          · have hke : k = 2 := by omega
            subst hke
            exact stepAt_matrixLoad_2 w p x
          · rcases Nat.lt_or_ge k 4 with h4 | h4
            · have hke : k = 3 := by omega
              subst hke
              exact stepAt_matrixLoad_3 w p x
            · have hke : k = 4 := by omega
              subst hke
              exact stepAt_matrixLoad_4 w p x
      · rcases Nat.lt_or_ge k 8 with h8 | h8
        · rcases Nat.lt_or_ge k 6 with h6 | h6
          · have hke : k = 5 := by omega
            subst hke
            exact stepAt_matrixLoad_5 w p x
          · rcases Nat.lt_or_ge k 7 with h7 | h7
            · have hke : k = 6 := by omega
              subst hke
              exact stepAt_matrixLoad_6 w p x
            · have hke : k = 7 := by omega
              subst hke
              exact stepAt_matrixLoad_7 w p x
        · rcases Nat.lt_or_ge k 9 with h9 | h9
          · have hke : k = 8 := by omega
            subst hke
            exact stepAt_matrixLoad_8 w p x
          · rcases Nat.lt_or_ge k 10 with h10 | h10
            · have hke : k = 9 := by omega
              subst hke
              exact stepAt_matrixLoad_9 w p x
            · have hke : k = 10 := by omega
              subst hke
              exact stepAt_matrixLoad_10 w p x
    · rcases Nat.lt_or_ge k 16 with h16 | h16
      · rcases Nat.lt_or_ge k 13 with h13 | h13
        · rcases Nat.lt_or_ge k 12 with h12 | h12
          · have hke : k = 11 := by omega
            subst hke
            exact stepAt_matrixLoad_11 w p x
          · have hke : k = 12 := by omega
            subst hke
            exact stepAt_matrixLoad_12 w p x
        · rcases Nat.lt_or_ge k 14 with h14 | h14
          · have hke : k = 13 := by omega
            subst hke
            exact stepAt_matrixLoad_13 w p x
          · rcases Nat.lt_or_ge k 15 with h15 | h15
            · have hke : k = 14 := by omega
              subst hke
              exact stepAt_matrixLoad_14 w p x
            · have hke : k = 15 := by omega
              subst hke
              exact stepAt_matrixLoad_15 w p x
      · rcases Nat.lt_or_ge k 19 with h19 | h19
        · rcases Nat.lt_or_ge k 17 with h17 | h17
          · have hke : k = 16 := by omega
            subst hke
            exact stepAt_matrixLoad_16 w p x
          · rcases Nat.lt_or_ge k 18 with h18 | h18
            · have hke : k = 17 := by omega
              subst hke
              exact stepAt_matrixLoad_17 w p x
            · have hke : k = 18 := by omega
              subst hke
              exact stepAt_matrixLoad_18 w p x
        · rcases Nat.lt_or_ge k 20 with h20 | h20
          · have hke : k = 19 := by omega
            subst hke
            exact stepAt_matrixLoad_19 w p x
          · rcases Nat.lt_or_ge k 21 with h21 | h21
            · have hke : k = 20 := by omega
              subst hke
              exact stepAt_matrixLoad_20 w p x
            · have hke : k = 21 := by omega
              subst hke
              exact stepAt_matrixLoad_21 w p x
  · rcases Nat.lt_or_ge k 33 with h33 | h33
    · rcases Nat.lt_or_ge k 27 with h27 | h27
      · rcases Nat.lt_or_ge k 24 with h24 | h24
        · rcases Nat.lt_or_ge k 23 with h23 | h23
          · have hke : k = 22 := by omega
            subst hke
            exact stepAt_matrixLoad_22 w p x
          · have hke : k = 23 := by omega
            subst hke
            exact stepAt_matrixLoad_23 w p x
        · rcases Nat.lt_or_ge k 25 with h25 | h25
          · have hke : k = 24 := by omega
            subst hke
            exact stepAt_matrixLoad_24 w p x
          · rcases Nat.lt_or_ge k 26 with h26 | h26
            · have hke : k = 25 := by omega
              subst hke
              exact stepAt_matrixLoad_25 w p x
            · have hke : k = 26 := by omega
              subst hke
              exact stepAt_matrixLoad_26 w p x
      · rcases Nat.lt_or_ge k 30 with h30 | h30
        · rcases Nat.lt_or_ge k 28 with h28 | h28
          · have hke : k = 27 := by omega
            subst hke
            exact stepAt_matrixLoad_27 w p x
          · rcases Nat.lt_or_ge k 29 with h29 | h29
            · have hke : k = 28 := by omega
              subst hke
              exact stepAt_matrixLoad_28 w p x
            · have hke : k = 29 := by omega
              subst hke
              exact stepAt_matrixLoad_29 w p x
        · rcases Nat.lt_or_ge k 31 with h31 | h31
          · have hke : k = 30 := by omega
            subst hke
            exact stepAt_matrixLoad_30 w p x
          · rcases Nat.lt_or_ge k 32 with h32 | h32
            · have hke : k = 31 := by omega
              subst hke
              exact stepAt_matrixLoad_31 w p x
            · have hke : k = 32 := by omega
              subst hke
              exact stepAt_matrixLoad_32 w p x
    · rcases Nat.lt_or_ge k 38 with h38 | h38
      · rcases Nat.lt_or_ge k 35 with h35 | h35
        · rcases Nat.lt_or_ge k 34 with h34 | h34
          · have hke : k = 33 := by omega
            subst hke
            exact stepAt_matrixLoad_33 w p x
          · have hke : k = 34 := by omega
            subst hke
            exact stepAt_matrixLoad_34 w p x
        · rcases Nat.lt_or_ge k 36 with h36 | h36
          · have hke : k = 35 := by omega
            subst hke
            exact stepAt_matrixLoad_35 w p x
          · rcases Nat.lt_or_ge k 37 with h37 | h37
            · have hke : k = 36 := by omega
              subst hke
              exact stepAt_matrixLoad_36 w p x
            · have hke : k = 37 := by omega
              subst hke
              exact stepAt_matrixLoad_37 w p x
      · rcases Nat.lt_or_ge k 41 with h41 | h41
        · rcases Nat.lt_or_ge k 39 with h39 | h39
          · have hke : k = 38 := by omega
            subst hke
            exact stepAt_matrixLoad_38 w p x
          · rcases Nat.lt_or_ge k 40 with h40 | h40
            · have hke : k = 39 := by omega
              subst hke
              exact stepAt_matrixLoad_39 w p x
            · have hke : k = 40 := by omega
              subst hke
              exact stepAt_matrixLoad_40 w p x
        · rcases Nat.lt_or_ge k 42 with h42 | h42
          · have hke : k = 41 := by omega
            subst hke
            exact stepAt_matrixLoad_41 w p x
          · rcases Nat.lt_or_ge k 43 with h43 | h43
            · have hke : k = 42 := by omega
              subst hke
              exact stepAt_matrixLoad_42 w p x
            · have hke : k = 43 := by omega
              subst hke
              exact stepAt_matrixLoad_43 w p x

theorem stepAt_warpMma (hL : Launched L) (j : Fin 104) :
    (codeFrom L g d0).StepAt ⟨.warpMma j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 52 with h52 | h52
  · rcases Nat.lt_or_ge k 26 with h26 | h26
    · rcases Nat.lt_or_ge k 13 with h13 | h13
      · rcases Nat.lt_or_ge k 6 with h6 | h6
        · rcases Nat.lt_or_ge k 3 with h3 | h3
          · rcases Nat.lt_or_ge k 1 with h1 | h1
            · have hke : k = 0 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_0_step
            · rcases Nat.lt_or_ge k 2 with h2 | h2
              · have hke : k = 1 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_1_step
              · have hke : k = 2 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_2_step
          · rcases Nat.lt_or_ge k 4 with h4 | h4
            · have hke : k = 3 := by omega
              subst hke
              exact stepAt_warpMma_3 w p x
            · rcases Nat.lt_or_ge k 5 with h5 | h5
              · have hke : k = 4 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_4_step
              · have hke : k = 5 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_5_step
        · rcases Nat.lt_or_ge k 9 with h9 | h9
          · rcases Nat.lt_or_ge k 7 with h7 | h7
            · have hke : k = 6 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_6_step
            · rcases Nat.lt_or_ge k 8 with h8 | h8
              · have hke : k = 7 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_7_step
              · have hke : k = 8 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_8_step
          · rcases Nat.lt_or_ge k 11 with h11 | h11
            · rcases Nat.lt_or_ge k 10 with h10 | h10
              · have hke : k = 9 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_9_step
              · have hke : k = 10 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_10_step
            · rcases Nat.lt_or_ge k 12 with h12 | h12
              · have hke : k = 11 := by omega
                subst hke
                exact stepAt_warpMma_11 w p x
              · have hke : k = 12 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_12_step
      · rcases Nat.lt_or_ge k 19 with h19 | h19
        · rcases Nat.lt_or_ge k 16 with h16 | h16
          · rcases Nat.lt_or_ge k 14 with h14 | h14
            · have hke : k = 13 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_13_step
            · rcases Nat.lt_or_ge k 15 with h15 | h15
              · have hke : k = 14 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_14_step
              · have hke : k = 15 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_15_step
          · rcases Nat.lt_or_ge k 17 with h17 | h17
            · have hke : k = 16 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_16_step
            · rcases Nat.lt_or_ge k 18 with h18 | h18
              · have hke : k = 17 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_17_step
              · have hke : k = 18 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_18_step
        · rcases Nat.lt_or_ge k 22 with h22 | h22
          · rcases Nat.lt_or_ge k 20 with h20 | h20
            · have hke : k = 19 := by omega
              subst hke
              exact stepAt_warpMma_19 w p x
            · rcases Nat.lt_or_ge k 21 with h21 | h21
              · have hke : k = 20 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_20_step
              · have hke : k = 21 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_21_step
          · rcases Nat.lt_or_ge k 24 with h24 | h24
            · rcases Nat.lt_or_ge k 23 with h23 | h23
              · have hke : k = 22 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_22_step
              · have hke : k = 23 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_23_step
            · rcases Nat.lt_or_ge k 25 with h25 | h25
              · have hke : k = 24 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_24_step
              · have hke : k = 25 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_25_step
    · rcases Nat.lt_or_ge k 39 with h39 | h39
      · rcases Nat.lt_or_ge k 32 with h32 | h32
        · rcases Nat.lt_or_ge k 29 with h29 | h29
          · rcases Nat.lt_or_ge k 27 with h27 | h27
            · have hke : k = 26 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_26_step
            · rcases Nat.lt_or_ge k 28 with h28 | h28
              · have hke : k = 27 := by omega
                subst hke
                exact stepAt_warpMma_27 w p x
              · have hke : k = 28 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_28_step
          · rcases Nat.lt_or_ge k 30 with h30 | h30
            · have hke : k = 29 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_29_step
            · rcases Nat.lt_or_ge k 31 with h31 | h31
              · have hke : k = 30 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_30_step
              · have hke : k = 31 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_31_step
        · rcases Nat.lt_or_ge k 35 with h35 | h35
          · rcases Nat.lt_or_ge k 33 with h33 | h33
            · have hke : k = 32 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_32_step
            · rcases Nat.lt_or_ge k 34 with h34 | h34
              · have hke : k = 33 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_33_step
              · have hke : k = 34 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_34_step
          · rcases Nat.lt_or_ge k 37 with h37 | h37
            · rcases Nat.lt_or_ge k 36 with h36 | h36
              · have hke : k = 35 := by omega
                subst hke
                exact stepAt_warpMma_35 w p x
              · have hke : k = 36 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_36_step
            · rcases Nat.lt_or_ge k 38 with h38 | h38
              · have hke : k = 37 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_37_step
              · have hke : k = 38 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_38_step
      · rcases Nat.lt_or_ge k 45 with h45 | h45
        · rcases Nat.lt_or_ge k 42 with h42 | h42
          · rcases Nat.lt_or_ge k 40 with h40 | h40
            · have hke : k = 39 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_39_step
            · rcases Nat.lt_or_ge k 41 with h41 | h41
              · have hke : k = 40 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_40_step
              · have hke : k = 41 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_41_step
          · rcases Nat.lt_or_ge k 43 with h43 | h43
            · have hke : k = 42 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_42_step
            · rcases Nat.lt_or_ge k 44 with h44 | h44
              · have hke : k = 43 := by omega
                subst hke
                exact stepAt_warpMma_43 w p x
              · have hke : k = 44 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_44_step
        · rcases Nat.lt_or_ge k 48 with h48 | h48
          · rcases Nat.lt_or_ge k 46 with h46 | h46
            · have hke : k = 45 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_45_step
            · rcases Nat.lt_or_ge k 47 with h47 | h47
              · have hke : k = 46 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_46_step
              · have hke : k = 47 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_47_step
          · rcases Nat.lt_or_ge k 50 with h50 | h50
            · rcases Nat.lt_or_ge k 49 with h49 | h49
              · have hke : k = 48 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_48_step
              · have hke : k = 49 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_49_step
            · rcases Nat.lt_or_ge k 51 with h51 | h51
              · have hke : k = 50 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_50_step
              · have hke : k = 51 := by omega
                subst hke
                exact stepAt_warpMma_51 w p x
  · rcases Nat.lt_or_ge k 78 with h78 | h78
    · rcases Nat.lt_or_ge k 65 with h65 | h65
      · rcases Nat.lt_or_ge k 58 with h58 | h58
        · rcases Nat.lt_or_ge k 55 with h55 | h55
          · rcases Nat.lt_or_ge k 53 with h53 | h53
            · have hke : k = 52 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_52_step
            · rcases Nat.lt_or_ge k 54 with h54 | h54
              · have hke : k = 53 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_53_step
              · have hke : k = 54 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_54_step
          · rcases Nat.lt_or_ge k 56 with h56 | h56
            · have hke : k = 55 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_55_step
            · rcases Nat.lt_or_ge k 57 with h57 | h57
              · have hke : k = 56 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_56_step
              · have hke : k = 57 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_57_step
        · rcases Nat.lt_or_ge k 61 with h61 | h61
          · rcases Nat.lt_or_ge k 59 with h59 | h59
            · have hke : k = 58 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_58_step
            · rcases Nat.lt_or_ge k 60 with h60 | h60
              · have hke : k = 59 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_59_step
              · have hke : k = 60 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_60_step
          · rcases Nat.lt_or_ge k 63 with h63 | h63
            · rcases Nat.lt_or_ge k 62 with h62 | h62
              · have hke : k = 61 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_61_step
              · have hke : k = 62 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_62_step
            · rcases Nat.lt_or_ge k 64 with h64 | h64
              · have hke : k = 63 := by omega
                subst hke
                exact stepAt_warpMma_63 w p x
              · have hke : k = 64 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_64_step
      · rcases Nat.lt_or_ge k 71 with h71 | h71
        · rcases Nat.lt_or_ge k 68 with h68 | h68
          · rcases Nat.lt_or_ge k 66 with h66 | h66
            · have hke : k = 65 := by omega
              subst hke
              exact stepAt_warpMma_65 w p x
            · rcases Nat.lt_or_ge k 67 with h67 | h67
              · have hke : k = 66 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_66_step
              · have hke : k = 67 := by omega
                subst hke
                exact stepAt_warpMma_67 w p x
          · rcases Nat.lt_or_ge k 69 with h69 | h69
            · have hke : k = 68 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_68_step
            · rcases Nat.lt_or_ge k 70 with h70 | h70
              · have hke : k = 69 := by omega
                subst hke
                exact stepAt_warpMma_69 w p x
              · have hke : k = 70 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_70_step
        · rcases Nat.lt_or_ge k 74 with h74 | h74
          · rcases Nat.lt_or_ge k 72 with h72 | h72
            · have hke : k = 71 := by omega
              subst hke
              exact stepAt_warpMma_71 w p x
            · rcases Nat.lt_or_ge k 73 with h73 | h73
              · have hke : k = 72 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_72_step
              · have hke : k = 73 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_73_step
          · rcases Nat.lt_or_ge k 76 with h76 | h76
            · rcases Nat.lt_or_ge k 75 with h75 | h75
              · have hke : k = 74 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_74_step
              · have hke : k = 75 := by omega
                subst hke
                exact stepAt_warpMma_75 w p x
            · rcases Nat.lt_or_ge k 77 with h77 | h77
              · have hke : k = 76 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_76_step
              · have hke : k = 77 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_77_step
    · rcases Nat.lt_or_ge k 91 with h91 | h91
      · rcases Nat.lt_or_ge k 84 with h84 | h84
        · rcases Nat.lt_or_ge k 81 with h81 | h81
          · rcases Nat.lt_or_ge k 79 with h79 | h79
            · have hke : k = 78 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_78_step
            · rcases Nat.lt_or_ge k 80 with h80 | h80
              · have hke : k = 79 := by omega
                subst hke
                exact stepAt_warpMma_79 w p x
              · have hke : k = 80 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_80_step
          · rcases Nat.lt_or_ge k 82 with h82 | h82
            · have hke : k = 81 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_81_step
            · rcases Nat.lt_or_ge k 83 with h83 | h83
              · have hke : k = 82 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_82_step
              · have hke : k = 83 := by omega
                subst hke
                exact stepAt_warpMma_83 w p x
        · rcases Nat.lt_or_ge k 87 with h87 | h87
          · rcases Nat.lt_or_ge k 85 with h85 | h85
            · have hke : k = 84 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_84_step
            · rcases Nat.lt_or_ge k 86 with h86 | h86
              · have hke : k = 85 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_85_step
              · have hke : k = 86 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_86_step
          · rcases Nat.lt_or_ge k 89 with h89 | h89
            · rcases Nat.lt_or_ge k 88 with h88 | h88
              · have hke : k = 87 := by omega
                subst hke
                exact stepAt_warpMma_87 w p x
              · have hke : k = 88 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_88_step
            · rcases Nat.lt_or_ge k 90 with h90 | h90
              · have hke : k = 89 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_89_step
              · have hke : k = 90 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_90_step
      · rcases Nat.lt_or_ge k 97 with h97 | h97
        · rcases Nat.lt_or_ge k 94 with h94 | h94
          · rcases Nat.lt_or_ge k 92 with h92 | h92
            · have hke : k = 91 := by omega
              subst hke
              exact stepAt_warpMma_91 w p x
            · rcases Nat.lt_or_ge k 93 with h93 | h93
              · have hke : k = 92 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_92_step
              · have hke : k = 93 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_93_step
          · rcases Nat.lt_or_ge k 95 with h95 | h95
            · have hke : k = 94 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_94_step
            · rcases Nat.lt_or_ge k 96 with h96 | h96
              · have hke : k = 95 := by omega
                subst hke
                exact stepAt_warpMma_95 w p x
              · have hke : k = 96 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_96_step
        · rcases Nat.lt_or_ge k 100 with h100 | h100
          · rcases Nat.lt_or_ge k 98 with h98 | h98
            · have hke : k = 97 := by omega
              subst hke
              exact Ref.flowStepAt Ref.Compute.mma_97_step
            · rcases Nat.lt_or_ge k 99 with h99 | h99
              · have hke : k = 98 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_98_step
              · have hke : k = 99 := by omega
                subst hke
                exact stepAt_warpMma_99 w p x
          · rcases Nat.lt_or_ge k 102 with h102 | h102
            · rcases Nat.lt_or_ge k 101 with h101 | h101
              · have hke : k = 100 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_100_step
              · have hke : k = 101 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_101_step
            · rcases Nat.lt_or_ge k 103 with h103 | h103
              · have hke : k = 102 := by omega
                subst hke
                exact Ref.flowStepAt Ref.Compute.mma_102_step
              · have hke : k = 103 := by omega
                subst hke
                exact stepAt_warpMma_103 w p x

theorem stepAt_matrixMove (hL : Launched L) (j : Fin 16) :
    (codeFrom L g d0).StepAt ⟨.matrixMove j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · rcases Nat.lt_or_ge k 4 with h4 | h4
    · rcases Nat.lt_or_ge k 2 with h2 | h2
      · rcases Nat.lt_or_ge k 1 with h1 | h1
        · have hke : k = 0 := by omega
          subst hke
          exact stepAt_matrixMove_0 w p x
        · have hke : k = 1 := by omega
          subst hke
          exact stepAt_matrixMove_1 w p x
      · rcases Nat.lt_or_ge k 3 with h3 | h3
        · have hke : k = 2 := by omega
          subst hke
          exact stepAt_matrixMove_2 w p x
        · have hke : k = 3 := by omega
          subst hke
          exact stepAt_matrixMove_3 w p x
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · rcases Nat.lt_or_ge k 5 with h5 | h5
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_matrixMove_4 w p x
        · have hke : k = 5 := by omega
          subst hke
          exact stepAt_matrixMove_5 w p x
      · rcases Nat.lt_or_ge k 7 with h7 | h7
        · have hke : k = 6 := by omega
          subst hke
          exact stepAt_matrixMove_6 w p x
        · have hke : k = 7 := by omega
          subst hke
          exact stepAt_matrixMove_7 w p x
  · rcases Nat.lt_or_ge k 12 with h12 | h12
    · rcases Nat.lt_or_ge k 10 with h10 | h10
      · rcases Nat.lt_or_ge k 9 with h9 | h9
        · have hke : k = 8 := by omega
          subst hke
          exact stepAt_matrixMove_8 w p x
        · have hke : k = 9 := by omega
          subst hke
          exact stepAt_matrixMove_9 w p x
      · rcases Nat.lt_or_ge k 11 with h11 | h11
        · have hke : k = 10 := by omega
          subst hke
          exact stepAt_matrixMove_10 w p x
        · have hke : k = 11 := by omega
          subst hke
          exact stepAt_matrixMove_11 w p x
    · rcases Nat.lt_or_ge k 14 with h14 | h14
      · rcases Nat.lt_or_ge k 13 with h13 | h13
        · have hke : k = 12 := by omega
          subst hke
          exact stepAt_matrixMove_12 w p x
        · have hke : k = 13 := by omega
          subst hke
          exact stepAt_matrixMove_13 w p x
      · rcases Nat.lt_or_ge k 15 with h15 | h15
        · have hke : k = 14 := by omega
          subst hke
          exact stepAt_matrixMove_14 w p x
        · have hke : k = 15 := by omega
          subst hke
          exact stepAt_matrixMove_15 w p x

theorem stepAt_matrixStore (hL : Launched L) (j : Fin 18) :
    (codeFrom L g d0).StepAt ⟨.matrixStore j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 9 with h9 | h9
  · rcases Nat.lt_or_ge k 4 with h4 | h4
    · rcases Nat.lt_or_ge k 2 with h2 | h2
      · rcases Nat.lt_or_ge k 1 with h1 | h1
        · have hke : k = 0 := by omega
          subst hke
          exact stepAt_matrixStore_0 w p x
        · have hke : k = 1 := by omega
          subst hke
          exact stepAt_matrixStore_1 w p x
      · rcases Nat.lt_or_ge k 3 with h3 | h3
        · have hke : k = 2 := by omega
          subst hke
          exact stepAt_matrixStore_2 w p x
        · have hke : k = 3 := by omega
          subst hke
          exact stepAt_matrixStore_3 w p x
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · rcases Nat.lt_or_ge k 5 with h5 | h5
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_matrixStore_4 w p x
        · have hke : k = 5 := by omega
          subst hke
          exact stepAt_matrixStore_5 w p x
      · rcases Nat.lt_or_ge k 7 with h7 | h7
        · have hke : k = 6 := by omega
          subst hke
          exact stepAt_matrixStore_6 w p x
        · rcases Nat.lt_or_ge k 8 with h8 | h8
          · have hke : k = 7 := by omega
            subst hke
            exact stepAt_matrixStore_7 w p x
          · have hke : k = 8 := by omega
            subst hke
            exact stepAt_matrixStore_8 w p x
  · rcases Nat.lt_or_ge k 13 with h13 | h13
    · rcases Nat.lt_or_ge k 11 with h11 | h11
      · rcases Nat.lt_or_ge k 10 with h10 | h10
        · have hke : k = 9 := by omega
          subst hke
          exact stepAt_matrixStore_9 w p x
        · have hke : k = 10 := by omega
          subst hke
          exact stepAt_matrixStore_10 w p x
      · rcases Nat.lt_or_ge k 12 with h12 | h12
        · have hke : k = 11 := by omega
          subst hke
          exact stepAt_matrixStore_11 w p x
        · have hke : k = 12 := by omega
          subst hke
          exact stepAt_matrixStore_12 w p x
    · rcases Nat.lt_or_ge k 15 with h15 | h15
      · rcases Nat.lt_or_ge k 14 with h14 | h14
        · have hke : k = 13 := by omega
          subst hke
          exact stepAt_matrixStore_13 w p x
        · have hke : k = 14 := by omega
          subst hke
          exact stepAt_matrixStore_14 w p x
      · rcases Nat.lt_or_ge k 16 with h16 | h16
        · have hke : k = 15 := by omega
          subst hke
          exact stepAt_matrixStore_15 w p x
        · rcases Nat.lt_or_ge k 17 with h17 | h17
          · have hke : k = 16 := by omega
            subst hke
            exact stepAt_matrixStore_16 w p x
          · have hke : k = 17 := by omega
            subst hke
            exact stepAt_matrixStore_17 w p x

theorem stepAt_bulkCommit (hL : Launched L) (j : Fin 2) :
    (codeFrom L g d0).StepAt ⟨.bulkCommit j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 1 with h1 | h1
  · have hke : k = 0 := by omega
    subst hke
    exact stepAt_bulkCommit_0 w p x
  · have hke : k = 1 := by omega
    subst hke
    exact Ref.flowStepAt Ref.Epilogue.bulk_commit_step

theorem stepAt_bulkWait (hL : Launched L) (j : Fin 2) :
    (codeFrom L g d0).StepAt ⟨.bulkWait j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 1 with h1 | h1
  · have hke : k = 0 := by omega
    subst hke
    exact stepAt_bulkWait_0 w p x hL
  · have hke : k = 1 := by omega
    subst hke
    exact Ref.flowStepAt Ref.Epilogue.bulk_wait_step

theorem stepAt_exit (hL : Launched L) (j : Fin 1) :
    (codeFrom L g d0).StepAt ⟨.exit j, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  have hke : k = 0 := by omega
  subst hke
  exact Ref.flowStepAt (Ref.Epilogue.exit_step L g d0 w p x)

theorem stepAt_matrixLoadMx (hL : Launched L) (j : Fin 44) (row : List (Option Byte)) :
    (codeFrom L g d0).StepAt ⟨.matrixLoadMx j row, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 22 with h22 | h22
  · rcases Nat.lt_or_ge k 11 with h11 | h11
    · rcases Nat.lt_or_ge k 5 with h5 | h5
      · rcases Nat.lt_or_ge k 2 with h2 | h2
        · rcases Nat.lt_or_ge k 1 with h1 | h1
          · have hke : k = 0 := by omega
            subst hke
            exact stepAt_matrixLoadMx_0 w p x row
          · have hke : k = 1 := by omega
            subst hke
            exact stepAt_matrixLoadMx_1 w p x row
        · rcases Nat.lt_or_ge k 3 with h3 | h3
          · have hke : k = 2 := by omega
            subst hke
            exact stepAt_matrixLoadMx_2 w p x row
          · rcases Nat.lt_or_ge k 4 with h4 | h4
            · have hke : k = 3 := by omega
              subst hke
              exact stepAt_matrixLoadMx_3 w p x row
            · have hke : k = 4 := by omega
              subst hke
              exact stepAt_matrixLoadMx_4 w p x row
      · rcases Nat.lt_or_ge k 8 with h8 | h8
        · rcases Nat.lt_or_ge k 6 with h6 | h6
          · have hke : k = 5 := by omega
            subst hke
            exact stepAt_matrixLoadMx_5 w p x row
          · rcases Nat.lt_or_ge k 7 with h7 | h7
            · have hke : k = 6 := by omega
              subst hke
              exact stepAt_matrixLoadMx_6 w p x row
            · have hke : k = 7 := by omega
              subst hke
              exact stepAt_matrixLoadMx_7 w p x row
        · rcases Nat.lt_or_ge k 9 with h9 | h9
          · have hke : k = 8 := by omega
            subst hke
            exact stepAt_matrixLoadMx_8 w p x row
          · rcases Nat.lt_or_ge k 10 with h10 | h10
            · have hke : k = 9 := by omega
              subst hke
              exact stepAt_matrixLoadMx_9 w p x row
            · have hke : k = 10 := by omega
              subst hke
              exact stepAt_matrixLoadMx_10 w p x row
    · rcases Nat.lt_or_ge k 16 with h16 | h16
      · rcases Nat.lt_or_ge k 13 with h13 | h13
        · rcases Nat.lt_or_ge k 12 with h12 | h12
          · have hke : k = 11 := by omega
            subst hke
            exact stepAt_matrixLoadMx_11 w p x row
          · have hke : k = 12 := by omega
            subst hke
            exact stepAt_matrixLoadMx_12 w p x row
        · rcases Nat.lt_or_ge k 14 with h14 | h14
          · have hke : k = 13 := by omega
            subst hke
            exact stepAt_matrixLoadMx_13 w p x row
          · rcases Nat.lt_or_ge k 15 with h15 | h15
            · have hke : k = 14 := by omega
              subst hke
              exact stepAt_matrixLoadMx_14 w p x row
            · have hke : k = 15 := by omega
              subst hke
              exact stepAt_matrixLoadMx_15 w p x row
      · rcases Nat.lt_or_ge k 19 with h19 | h19
        · rcases Nat.lt_or_ge k 17 with h17 | h17
          · have hke : k = 16 := by omega
            subst hke
            exact stepAt_matrixLoadMx_16 w p x row
          · rcases Nat.lt_or_ge k 18 with h18 | h18
            · have hke : k = 17 := by omega
              subst hke
              exact stepAt_matrixLoadMx_17 w p x row
            · have hke : k = 18 := by omega
              subst hke
              exact stepAt_matrixLoadMx_18 w p x row
        · rcases Nat.lt_or_ge k 20 with h20 | h20
          · have hke : k = 19 := by omega
            subst hke
            exact stepAt_matrixLoadMx_19 w p x row
          · rcases Nat.lt_or_ge k 21 with h21 | h21
            · have hke : k = 20 := by omega
              subst hke
              exact stepAt_matrixLoadMx_20 w p x row
            · have hke : k = 21 := by omega
              subst hke
              exact stepAt_matrixLoadMx_21 w p x row
  · rcases Nat.lt_or_ge k 33 with h33 | h33
    · rcases Nat.lt_or_ge k 27 with h27 | h27
      · rcases Nat.lt_or_ge k 24 with h24 | h24
        · rcases Nat.lt_or_ge k 23 with h23 | h23
          · have hke : k = 22 := by omega
            subst hke
            exact stepAt_matrixLoadMx_22 w p x row
          · have hke : k = 23 := by omega
            subst hke
            exact stepAt_matrixLoadMx_23 w p x row
        · rcases Nat.lt_or_ge k 25 with h25 | h25
          · have hke : k = 24 := by omega
            subst hke
            exact stepAt_matrixLoadMx_24 w p x row
          · rcases Nat.lt_or_ge k 26 with h26 | h26
            · have hke : k = 25 := by omega
              subst hke
              exact stepAt_matrixLoadMx_25 w p x row
            · have hke : k = 26 := by omega
              subst hke
              exact stepAt_matrixLoadMx_26 w p x row
      · rcases Nat.lt_or_ge k 30 with h30 | h30
        · rcases Nat.lt_or_ge k 28 with h28 | h28
          · have hke : k = 27 := by omega
            subst hke
            exact stepAt_matrixLoadMx_27 w p x row
          · rcases Nat.lt_or_ge k 29 with h29 | h29
            · have hke : k = 28 := by omega
              subst hke
              exact stepAt_matrixLoadMx_28 w p x row
            · have hke : k = 29 := by omega
              subst hke
              exact stepAt_matrixLoadMx_29 w p x row
        · rcases Nat.lt_or_ge k 31 with h31 | h31
          · have hke : k = 30 := by omega
            subst hke
            exact stepAt_matrixLoadMx_30 w p x row
          · rcases Nat.lt_or_ge k 32 with h32 | h32
            · have hke : k = 31 := by omega
              subst hke
              exact stepAt_matrixLoadMx_31 w p x row
            · have hke : k = 32 := by omega
              subst hke
              exact stepAt_matrixLoadMx_32 w p x row
    · rcases Nat.lt_or_ge k 38 with h38 | h38
      · rcases Nat.lt_or_ge k 35 with h35 | h35
        · rcases Nat.lt_or_ge k 34 with h34 | h34
          · have hke : k = 33 := by omega
            subst hke
            exact stepAt_matrixLoadMx_33 w p x row
          · have hke : k = 34 := by omega
            subst hke
            exact stepAt_matrixLoadMx_34 w p x row
        · rcases Nat.lt_or_ge k 36 with h36 | h36
          · have hke : k = 35 := by omega
            subst hke
            exact stepAt_matrixLoadMx_35 w p x row
          · rcases Nat.lt_or_ge k 37 with h37 | h37
            · have hke : k = 36 := by omega
              subst hke
              exact stepAt_matrixLoadMx_36 w p x row
            · have hke : k = 37 := by omega
              subst hke
              exact stepAt_matrixLoadMx_37 w p x row
      · rcases Nat.lt_or_ge k 41 with h41 | h41
        · rcases Nat.lt_or_ge k 39 with h39 | h39
          · have hke : k = 38 := by omega
            subst hke
            exact stepAt_matrixLoadMx_38 w p x row
          · rcases Nat.lt_or_ge k 40 with h40 | h40
            · have hke : k = 39 := by omega
              subst hke
              exact stepAt_matrixLoadMx_39 w p x row
            · have hke : k = 40 := by omega
              subst hke
              exact stepAt_matrixLoadMx_40 w p x row
        · rcases Nat.lt_or_ge k 42 with h42 | h42
          · have hke : k = 41 := by omega
            subst hke
            exact stepAt_matrixLoadMx_41 w p x row
          · rcases Nat.lt_or_ge k 43 with h43 | h43
            · have hke : k = 42 := by omega
              subst hke
              exact stepAt_matrixLoadMx_42 w p x row
            · have hke : k = 43 := by omega
              subst hke
              exact stepAt_matrixLoadMx_43 w p x row

theorem stepAt_matrixStoreWr (hL : Launched L) (j : Fin 18) (row : List (Option Byte)) :
    (codeFrom L g d0).StepAt ⟨.matrixStoreWr j row, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  rcases Nat.lt_or_ge k 9 with h9 | h9
  · rcases Nat.lt_or_ge k 4 with h4 | h4
    · rcases Nat.lt_or_ge k 2 with h2 | h2
      · rcases Nat.lt_or_ge k 1 with h1 | h1
        · have hke : k = 0 := by omega
          subst hke
          exact stepAt_matrixStoreWr_0 w p x row
        · have hke : k = 1 := by omega
          subst hke
          exact stepAt_matrixStoreWr_1 w p x row
      · rcases Nat.lt_or_ge k 3 with h3 | h3
        · have hke : k = 2 := by omega
          subst hke
          exact stepAt_matrixStoreWr_2 w p x row
        · have hke : k = 3 := by omega
          subst hke
          exact stepAt_matrixStoreWr_3 w p x row
    · rcases Nat.lt_or_ge k 6 with h6 | h6
      · rcases Nat.lt_or_ge k 5 with h5 | h5
        · have hke : k = 4 := by omega
          subst hke
          exact stepAt_matrixStoreWr_4 w p x row
        · have hke : k = 5 := by omega
          subst hke
          exact stepAt_matrixStoreWr_5 w p x row
      · rcases Nat.lt_or_ge k 7 with h7 | h7
        · have hke : k = 6 := by omega
          subst hke
          exact stepAt_matrixStoreWr_6 w p x row
        · rcases Nat.lt_or_ge k 8 with h8 | h8
          · have hke : k = 7 := by omega
            subst hke
            exact stepAt_matrixStoreWr_7 w p x row
          · have hke : k = 8 := by omega
            subst hke
            exact stepAt_matrixStoreWr_8 w p x row
  · rcases Nat.lt_or_ge k 13 with h13 | h13
    · rcases Nat.lt_or_ge k 11 with h11 | h11
      · rcases Nat.lt_or_ge k 10 with h10 | h10
        · have hke : k = 9 := by omega
          subst hke
          exact stepAt_matrixStoreWr_9 w p x row
        · have hke : k = 10 := by omega
          subst hke
          exact stepAt_matrixStoreWr_10 w p x row
      · rcases Nat.lt_or_ge k 12 with h12 | h12
        · have hke : k = 11 := by omega
          subst hke
          exact stepAt_matrixStoreWr_11 w p x row
        · have hke : k = 12 := by omega
          subst hke
          exact stepAt_matrixStoreWr_12 w p x row
    · rcases Nat.lt_or_ge k 15 with h15 | h15
      · rcases Nat.lt_or_ge k 14 with h14 | h14
        · have hke : k = 13 := by omega
          subst hke
          exact stepAt_matrixStoreWr_13 w p x row
        · have hke : k = 14 := by omega
          subst hke
          exact stepAt_matrixStoreWr_14 w p x row
      · rcases Nat.lt_or_ge k 16 with h16 | h16
        · have hke : k = 15 := by omega
          subst hke
          exact stepAt_matrixStoreWr_15 w p x row
        · rcases Nat.lt_or_ge k 17 with h17 | h17
          · have hke : k = 16 := by omega
            subst hke
            exact stepAt_matrixStoreWr_16 w p x row
          · have hke : k = 17 := by omega
            subst hke
            exact stepAt_matrixStoreWr_17 w p x row

theorem stepAt_loadEl1 (hL : Launched L) (j : Fin 1) (v0 : Value) :
    (codeFrom L g d0).StepAt ⟨.loadEl1 j v0, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  have hke : k = 0 := by omega
  subst hke
  exact stepAt_loadEl1_0 w p x v0

theorem stepAt_loadEl2 (hL : Launched L) (j : Fin 1) (v0 v1 : Value) :
    (codeFrom L g d0).StepAt ⟨.loadEl2 j v0 v1, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  have hke : k = 0 := by omega
  subst hke
  exact stepAt_loadEl2_0 w p x v0 v1

theorem stepAt_loadEl3 (hL : Launched L) (j : Fin 1) (v0 v1 v2 : Value) :
    (codeFrom L g d0).StepAt ⟨.loadEl3 j v0 v1 v2, w, p, x⟩ := by
  obtain ⟨k, hk⟩ := j
  have hke : k = 0 := by omega
  subst hke
  exact stepAt_loadEl3_0 w p x v0 v1 v2

/-- **The step obligation of every state**, under the launch facts (`Launched`, which
`Start.lean` proves from the specification's precondition). -/
theorem stepAt (hL : Launched L) (d : D) : (codeFrom L g d0).StepAt d := by
  obtain ⟨s, w, p, x⟩ := d
  cases s with
  | elect j => exact stepAt_elect w p x hL j
  | shfl j => exact stepAt_shfl w p x hL j
  | mbarInit j => exact stepAt_mbarInit w p x hL j
  | fenceMbarInit j => exact stepAt_fenceMbarInit w p x hL j
  | bar j => exact stepAt_bar w p x hL j
  | load j => exact stepAt_load w p x hL j
  | mbarArrive j => exact stepAt_mbarArrive w p x hL j
  | tensorCopy j => exact stepAt_tensorCopy w p x hL j
  | mbarWait j => exact stepAt_mbarWait w p x hL j
  | fenceProxy j => exact stepAt_fenceProxy w p x hL j
  | store j => exact stepAt_store w p x hL j
  | trap j => exact stepAt_trap w p x j
  | matrixLoad j => exact stepAt_matrixLoad w p x hL j
  | warpMma j => exact stepAt_warpMma w p x hL j
  | matrixMove j => exact stepAt_matrixMove w p x hL j
  | matrixStore j => exact stepAt_matrixStore w p x hL j
  | bulkCommit j => exact stepAt_bulkCommit w p x hL j
  | bulkWait j => exact stepAt_bulkWait w p x hL j
  | exit j => exact stepAt_exit w p x hL j
  | matrixLoadMx j row => exact stepAt_matrixLoadMx w p x hL j row
  | matrixStoreWr j row => exact stepAt_matrixStoreWr w p x hL j row
  | loadEl1 j v0 => exact stepAt_loadEl1 w p x hL j v0
  | loadEl2 j v0 v1 => exact stepAt_loadEl2 w p x hL j v0 v1
  | loadEl3 j v0 v1 v2 => exact stepAt_loadEl3 w p x hL j v0 v1 v2

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # The thread machine is sound

Every state of the thread machine meets its step obligation (`StepAt.lean`: all 836 sites, 901
states with the second events of `ldmatrix`/`stmatrix` and the elements of the vector load), and
a launched thread reaches the machine's first state (`Start.lean`). Both need the launch facts
`Launched L` only (five scalar parameters and the two parameter objects the code reads), which
the specification's precondition gives (`Launched.of_pre`).

Nothing else of the precondition is used, and nothing about the thread: where an instruction
asks more (a `cvta.shared.u64` of a thread that is not launched, a shared pointer moved out of
its range, bytes that do not rebuild), the machine's transition says that the thread is dead,
which is what Core does. The bound `g < L.threads` is a hypothesis of `start` that its proof
does not use; it is kept in the statements so that they do not change if it becomes needed. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow

variable {L : Launch} {g : Nat}

/-- **Soundness from the launch facts.** -/
theorem sound_of_launched (hL : Launched L) (hg : g < L.threads) : (code L g).Sound where
  start := start hL hg
  steps := fun d => stepAt hL d

/-- **The thread machine of every thread of a launch that meets the specification's
precondition is sound.** -/
theorem sound {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads) :
    (code L g).Sound :=
  sound_of_launched (Launched.of_pre hpre) hg

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end
