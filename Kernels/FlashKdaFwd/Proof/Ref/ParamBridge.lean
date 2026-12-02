-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
import Lemmas.V5.Core.Values
import Lemmas.V5.Core.Tmpl
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount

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
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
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
theorem phase_inv {K : Kernel} {A : List Assumption} {C : (g : Nat) → PCC.Code K A L g}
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
theorem phase_event {K : Kernel} {A : List Assumption} {C : (g : Nat) → PCC.Code K A L g}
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
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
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
