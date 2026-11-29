-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.Export
public import Kernels.TmlFa4Fwd.Proof.Top.Prog.Issue
public import Kernels.TmlFa4Fwd.Proof.Top.Register
public import Lemmas.Kernel.Progress.Blocked
public import Lemmas.Kernel.Progress.WarpCollPair
public import Kernels.TmlFa4Fwd.Proof.Epilogue.Export.Coll
public import Kernels.TmlFa4Fwd.Proof.Common.Start0
import Kernels.TmlFa4Fwd.Proof.Top.Base
import Kernels.TmlFa4Fwd.Proof.Common.Sound
import Kernels.TmlFa4Fwd.Proof.Top.Prog.Entry
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Common.NoUb
import Kernels.TmlFa4Fwd.Proof.Common.NoUb0

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Top

section CollCommon
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- Whether an instruction is a warp collective. -/
@[expose] def warpO : Option Instr → Bool
  | some ins => decide (Descent.opKind ins.op = .warp)
  | none => false

/-- Whether the instruction at a position is a warp collective. -/
@[expose] def warpPc (pc : Nat) : Bool := warpO kernel.code[pc]?

/-- A state at a position of the code is at a warp collective when its instruction is one. -/
theorem collAt_iff {σ : (thread p L g).D} (hc : (kernel.code[(thread p L g).pc σ]?).isSome) :
    CollAt p L g σ ↔ warpPc ((thread p L g).pc σ) = true := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp hc
  simp only [CollAt, RestAt, warpPc, warpO, hi, Option.some.injEq, forall_eq', decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by rw [h]; rfl, h⟩

/-- The static part of the instruction at a position, when its operands are immediates. -/
@[expose] def pcShape (pc : Nat) : Sched.CollShape :=
  ((kernel.code[pc]?).bind fun ins => opShape ins.op).getD (.shfl .up 0 0)

/-- Whether an instruction has an immediate static part naming the whole warp. -/
@[expose] def staticO : Option Instr → Bool
  | some ins => match opShape ins.op with
    | some (.shfl ..) => true
    | some (.elect m) | some (.warpBar m) | some (.vote m) => m == 4294967295
    | none => false
  | none => false

/-- Whether the instruction at a position has an immediate static part naming the whole warp. -/
@[expose] def staticPc (pc : Nat) : Bool := staticO kernel.code[pc]?

/-- The static part at a position with immediate operands. -/
theorem shapeAt_static {S : ∀ g, (thread p L g).D → Sched.CollShape} {σ : (thread p L g).D}
    (hs : staticPc ((thread p L g).pc σ) = true) (hS : S g σ = pcShape ((thread p L g).pc σ)) :
    Sched.ShapeAt (Progress.timed p L) S g σ := by
  unfold staticPc staticO at hs
  split at hs
  swap; · cases hs
  rename_i ins hi
  cases ho : opShape ins.op with
  | none => rw [ho] at hs; cases hs
  | some s =>
    have hSs : S g σ = s := by rw [hS]; simp [pcShape, hi, ho]
    refine ⟨?_, fun t ins' hAt hinv hi' => ?_⟩
    · rw [hSs]
      rw [ho] at hs
      cases s <;> simp_all [Sched.CollShape.Full]
    · have hii : ins' = ins := by
        have : kernel.code[(thread p L g).pc σ]? = some ins' := hi'
        rw [hi] at this
        exact (Option.some.inj this).symm
      subst hii
      refine ⟨?_, ?_⟩
      · cases hop : ins'.op <;> rw [hop] at ho <;> simp only [opShape, reduceCtorEq] at ho
        rfl
      · rw [hSs]
        exact Sched.warpOp_tmpl ho

/-- The template of a shuffle instruction: undefined behaviour or a shuffle. -/
theorem shfl_tmpl {t : TState} {op : Op} (hsh : op.isShfl = true) :
    (∃ f, eventTmpl Assumptions.all L g t op = .ub f) ∨
      ∃ md a b c k, eventTmpl Assumptions.all L g t op = .shfl md a b c k := by
  rcases eventTmpl_opTmpl (A := Assumptions.all) (L := L) (g := g) (t := t) op with hu | hm
  · exact .inl hu
  · right
    cases op <;> simp only [Op.isShfl, Bool.false_eq_true] at hsh
    rename_i w
    obtain ⟨kind, ty, dsts, srcs, mask⟩ := w
    cases kind <;> simp only [Bool.false_eq_true] at hsh
    exact hm

/-- **A lane of a warp past its register request, when another lane is past its own and released,
does not wait for its request.** -/
theorem not_regWait (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hs : SameWarp L g h) {i : Role} {d : (frag p L g i).D} {n
        : Cls → Nat}
    (hσ : Frame.stateAt (thread p L) X g (X.tr g).length = some (some (.inr ⟨i, d⟩, n)))
    (hE : ¬ IsEntry i d) (hrel : Step.Released L X g) : ¬ Sched.RegWait L X h := by
  rintro ⟨pc, inc, nn, inst, hreq, hnr⟩
  have hg := hs.1.1
  obtain ⟨j, hj, i', n', hj'⟩ := first_role _ _ _ hσ
  have hin : IsEntry i' (frag p L g i').init := by cases i' <;> first | rfl | trivial
  have hlt : j < (X.tr g).length := by
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact h
    · exfalso
      rw [h] at hj'
      have := hj'.symm.trans hσ
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at this
      obtain ⟨h1, -⟩ := this
      cases h1
      exact hE hin
  obtain ⟨e, he⟩ : ∃ e, X.get (g, j) = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hJ := (goodR' hp hX hg j).2 _ hj'
  obtain ⟨inc', nn', inst', hk⟩ := entry_fires hp hX hj' hin hJ he (by
    obtain ⟨pc,kind⟩ := e; rintro f rfl; exact hub ⟨_,pc,f,he⟩)
  obtain ⟨pc', kd⟩ := e
  simp only at hk
  subst hk
  have hsame := regMatch hp hX (e := (g, j)) (f := (h, (X.tr h).length - 1)) hg hs.1.2.1 hs he
    hreq
  refine hnr (SetMaxNReg.ready_of_sameRequest he hsame ?_)
  rcases Nat.lt_or_ge (j + 1) (X.tr g).length with h1 | h1
  · exact hX.dependency.ready _ (by simp [Returned, he, Kind.resume, h1])
  · obtain rfl : j = (X.tr g).length - 1 := by omega
    exact hrel.ready _ _ he rfl

end
end CollCommon

section CollSites
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- The instruction at a position. -/
@[expose] def insAt (n : Nat) : Option Instr := codeFrom (n / 256 * 256) n

theorem insAt_eq {n : Nat} : insAt n = kernel.code[n]? := codeFrom_eq (by omega)

/-- A site at `pc` is a collective's exactly when `wc`, with a static part unless `dyn`. -/
@[expose] def siteCk (dyn wc : Bool) (pc : Nat) : Bool :=
  warpO (insAt pc) == wc && (insAt pc).isSome && (!wc || dyn || staticO (insAt pc)) && (!dyn ||
    match insAt pc with
    | some ins => !ins.op.isLocal && ins.op.isShfl
    | none => false)

theorem siteCk_ok {dyn wc : Bool} {pc : Nat} (h : siteCk dyn wc pc = true) : warpPc pc = wc ∧
    (kernel.code[pc]?).isSome = true ∧ (wc = true → dyn = true ∨ staticPc pc = true) ∧
    (dyn = true → ∀ ins, kernel.code[pc]? = some ins →
      ins.op.isLocal = false ∧ ins.op.isShfl = true) := by
  simp only [siteCk, insAt_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun hc => ?_, fun hd ins hi => ?_⟩
  · rcases h3 with (h3 | h3) | h3
    · rw [h3] at hc; cases hc
    · exact .inl h3
    · exact .inr h3
  · rcases h4 with h4 | h4
    · rw [h4] at hd; cases hd
    · rw [hi] at h4
      simpa using h4

/-- The startup's collective sites. -/
@[expose] def startAt : Startup.Site → Bool
  | .sh _ | .elect _ => true
  | _ => false

private theorem start_ck : (∀ j : Fin 3, siteCk false true (Startup.Site.sh j).pc = true) ∧
    (∀ j : Fin 16, siteCk false true (Startup.Site.elect j).pc = true) ∧
    (∀ j : Fin 34, siteCk false false (Startup.Site.init j).pc = true) ∧
    siteCk false false Startup.Site.fence.pc = true ∧
    siteCk false false Startup.Site.bar.pc = true := by
  decide +kernel

/-- **A startup site is a collective's exactly at the shuffles and elections**, of static parts. -/
theorem start_site {s : Startup.Site} (h : ∀ r, s ≠ .enter r) :
    siteCk false (startAt s) s.pc = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := start_ck
  cases s with
  | sh j => exact h1 j
  | elect j => exact h2 j
  | init j => exact h3 j
  | fence => exact h4
  | bar => exact h5
  | enter r => exact absurd rfl (h r)

/-- **A state is at a collective exactly when its site is one.** -/
theorem collAt_of_site {σ : (thread p L g).D} {dyn wc : Bool}
    (h : siteCk dyn wc ((thread p L g).pc σ) = true) : CollAt p L g σ ↔ wc = true := by
  obtain ⟨h1, h2, -⟩ := siteCk_ok h
  rw [collAt_iff h2, h1]

/-- The static part of a choice's shuffle with the ballot `bal`. -/
@[expose] def choiceShape (tiles : Bool) (bal : BitVec 64) : Sched.CollShape :=
  if tiles then .shfl .idx (truncBits 32 (Epilogue.popc bal)).toNat 31
  else .shfl .idx (truncBits 32 (Epilogue.addi (Epilogue.popc bal) (-1))).toNat 31

private theorem tmplShape_mk {md : ShflMode} {a : Value} {b c : Nat}
    {k : Value → Bool → TState} :
    Sched.tmplShape (.shfl md a b c k) = some (.shfl md b c) := rfl

/-- **The static part of a state at a choice's shuffle**, from the events it fires. -/
theorem shapeAt_choice {σ : (thread p L g).D} {S : ∀ g, (thread p L g).D → Sched.CollShape}
    {tiles l : Bool} {d : Epilogue.D} {wc : Bool}
    (hck : siteCk true wc ((thread p L g).pc σ) = true)
    (hd : d.site = if tiles then .tiles l else .pre l) (hS : S g σ = choiceShape tiles d.bal)
    (hEv : ∀ t ins e o, (thread p L g).AtD σ t → (thread p L g).inv σ →
      kernel.code[(thread p L g).pc σ]? = some ins →
      Fires ((thread p L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o →
      (∀ f, e.kind ≠ .ub f) → Epilogue.Ev p L g d e) :
    Sched.ShapeAt (Progress.timed p L) S g σ := by
  refine ⟨?_, fun t ins hAt hinv hi => ?_⟩
  · rw [hS]
    cases tiles <;> simp [choiceShape, Sched.CollShape.Full]
  · obtain ⟨-, -, -, hdyn⟩ := siteCk_ok hck
    obtain ⟨hloc, hsh⟩ := hdyn rfl ins hi
    refine ⟨hloc, ?_⟩
    rcases shfl_tmpl (L := L) (g := g) (t := t) hsh with hu | ⟨md, a, b, c, k', hm⟩
    · exact .inl hu
    · right
      have := hEv t ins ⟨_, .shfl md a b c (.bits 32 0) false⟩ _ hAt hinv hi
        (by rw [hm]; exact ⟨_, _, rfl, rfl⟩) (fun _ => nofun)
      rw [hm, hS]
      cases tiles <;>
        simp only [Epilogue.Ev, hd, Bool.false_eq_true, ite_true, ite_false] at this <;>
        obtain ⟨recv, ok, hk⟩ := this <;>
        simp only [Kind.shfl.injEq] at hk <;>
        obtain ⟨e1, -, e2, e3, -, -⟩ := hk <;>
        rw [tmplShape_mk, e1, e2, e3] <;> rfl

end
end CollSites

section CollOfCls
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- A lane whose last event is a register request it does not wait for is released. -/
theorem released_of_setMax (hX : Consistent L kernel Assumptions.all m X) (hh : h < L.threads)
    {pc i n : Nat} {inc : Bool}
    (he : X.get (h, (X.tr h).length - 1) = some ⟨pc, .setMaxReg inc n i⟩)
    (hr : ¬ Sched.RegWait L X h) : Step.Released L X h := by
  by_contra hnr
  rcases Sched.thread_cases hX hh (fun pc n hk' => by
      rw [he] at hk'; cases hk') hnr with h | h | h | h | h | h | h
  · obtain ⟨pc, op, hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · exact hr h
  · obtain ⟨pc, grp, dst, act, hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · obtain ⟨id, c', pc, -, hk', -⟩ := h
    change X.get _ = _ at hk'
    rw [he] at hk'; cases hk'
  · obtain ⟨k, -, ⟨⟨ev, hk', hcl⟩, -⟩, -⟩ := h
    rw [he] at hk'; cases hk'
    cases hcl
  · obtain ⟨pc, id, c', hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · obtain ⟨pc, md, n, hk', -⟩ := h
    rw [he] at hk'; cases hk'

/-- A blocking event of a released lane is ready. -/
theorem ready_of_rel (hX : Consistent L kernel Assumptions.all m X) {y j : Nat} {e : Event}
    (he : X.get (y, j) = some e) (hk : e.kind.resume = .blocking false)
    (hrel : Step.Released L X y) : Ready L X (y, j) := by
  have hl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Nat.lt_or_ge (j + 1) (X.tr y).length with h1 | h1
  · refine hX.dependency.ready _ ?_
    unfold Returned
    rw [he]
    split
    · rename_i heq
      obtain rfl := Option.some.inj heq
      cases hk
    · rename_i ev _ heq
      obtain rfl := Option.some.inj heq
      rw [hk]
      exact h1
    · rename_i heq
      cases heq
  · obtain rfl : j = (X.tr y).length - 1 := by omega
    exact hrel.ready _ _ he hk

/-- The startup does not exit. -/
theorem start_not_exit {y pc : Nat} {s : Startup.D} (hx : exit L y s = none)
    (hev : Startup.Ev L y s ⟨pc, .exit⟩) : False := by
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site
  case enter r => simp [exit] at hx
  case sh j => fin_cases j <;> simp [Startup.Ev] at hev
  all_goals simp [Startup.Ev] at hev

/-- **A blocking event of the startup** of a warp but 0: the startup goes on past its shuffles, or
enters its role. -/
theorem start_last (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {w : Nat}
    (hw : Prologue.warpIndex L h = w) (h0 : w ≠ 0) (h16 : w < 2 ^ 31) {i : Nat} {s : Startup.D}
    {n : Cls → Nat} {e : Event}
    (he : X.get (h, i) = some e) (hσ : Frame.stateAt (thread p L) X h i = some (some (.inl s, n)))
    (hS : StartAt L w s n) (hb : ¬ Sched.Unblocking e.kind) :
    (thread p L h).next (.inl s, n) e ≠ none ∧
      ∀ σ', (thread p L h).next (.inl s, n) e = some (some σ') →
        (∃ s', σ'.1 = .inl s' ∧ ∀ j, s'.site ≠ .sh j) ∨
        ∃ i, σ'.1 = .inr ⟨i, (frag p L h i).init⟩ := by
  obtain ⟨hev, -⟩ := start_fired hp hX he hσ
  have hbar : s.site = .bar := by
    obtain ⟨site, x1, x2, x3⟩ := s
    by_contra hnb
    cases site <;> simp only [StartAt] at hS
    case sh j =>
      apply hb
      fin_cases j <;> simp only [Startup.Ev] at hev <;> obtain ⟨_, _, hk⟩ := hev <;> rw [hk] <;>
        trivial
    case fence =>
      apply hb
      simp only [Startup.Ev] at hev
      rw [hev]; trivial
    case bar => exact hnb rfl
  refine ⟨fun hn => hb ?_, fun σ' hσ' => ?_⟩
  · have := start_live hp hX he hσ hS hn
    rw [this]; trivial
  · rcases (start_next hp hw h0 h16 hS hev
      (fun j hj => by rw [hbar] at hj; cases hj)).2 σ' hσ' with ⟨s', hs', hS'⟩ | ⟨-, hen⟩
    · left
      obtain ⟨-, hbump⟩ := Code.counted_next_some (C := glued p L h) hσ'
      obtain ⟨σ', n'⟩ := σ'
      simp only at hs' hS' hbump
      subst hs'
      refine ⟨s', rfl, fun j hj => ?_⟩
      obtain ⟨site, x1, x2, x3⟩ := s
      obtain ⟨site', y1, y2, y3⟩ := s'
      simp only at hbar hj
      subst hbar
      subst hj
      simp only [StartAt] at hS hS'
      have h3 : n .shfl ≤ n' .shfl := by
        rw [hbump]; simp only [Code.bump]; omega
      have := j.isLt
      omega
    · rw [hen]
      unfold Code.enter
      cases exit L h (Startup.enterOf s) with
      | none =>
        refine .inl ⟨_, rfl, fun j hj => ?_⟩
        obtain ⟨r, hr⟩ := enterOf_isEnter s
        rw [hr] at hj; cases hj
      | some r => exact .inr ⟨r, rfl⟩

/-- The barrier enters a role, from its startup state. -/
theorem bar_last {s : Startup.D} {n : Cls → Nat} {e : Event} (hs : s.site = .bar)
    {σ' : (thread p L h).D} (hn : (thread p L h).next (.inl s, n) e = some (some σ')) :
    (∃ s' : Startup.D, σ'.1 = .inl s' ∧ ∃ r, s'.site = .enter r) ∨
      ∃ i, σ'.1 = .inr ⟨i, (frag p L h i).init⟩ := by
  obtain ⟨h1, -⟩ := Code.counted_next_some (C := glued p L h) hn
  have hsu : Startup.succ L h s e = some (some (Startup.enterOf s)) := by
    obtain ⟨site, x1, x2, x3⟩ := s
    simp only at hs
    subst hs
    rfl
  simp only [glued, Code.glue, Startup.code, hsu, Option.map_some, Option.some.injEq] at h1
  rw [← h1]
  unfold Code.enter
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl, enterOf_isEnter s⟩

/-- **A blocking event of the startup of warp 0**: the barrier, which enters a role. -/
theorem start_last0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {i : Nat} {s : Startup.D} {n : Cls → Nat} {e : Event}
    (he : X.get (h, i) = some e) (hσ : Frame.stateAt (thread p L) X h i = some (some (.inl s, n)))
    (hS : StartAt0 L s n) (hne : ∀ f, e.kind ≠ .ub f) (hb : ¬ Sched.Unblocking e.kind) :
    (thread p L h).next (.inl s, n) e ≠ none ∧ s.site = .bar := by
  refine ⟨fun hn => hb ?_, ?_⟩
  · rw [start0_live hp hX he hσ hS hne hn]; trivial
  · obtain ⟨hev, -⟩ := start_fired hp hX he hσ
    by_contra hnb
    apply hb
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kind⟩ := e
    cases site with
    | sh j =>
      fin_cases j <;> simp only [Startup.Ev] at hev <;> obtain ⟨_, _, hk⟩ := hev <;> rw [hk] <;>
        trivial
    | fence => simp only [Startup.Ev] at hev; rw [hev]; trivial
    | bar => exact absurd rfl hnb
    | elect j =>
      simp only [Startup.Ev] at hev
      rcases hev with ⟨_, _, -, hk⟩ | ⟨_, hk⟩ <;> rw [hk] <;> trivial
    | init q =>
      simp only [Startup.Ev] at hev
      rcases hev with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> rw [hk] <;> trivial
    | enter r => simp [StartAt0] at hS

/-- **The classification of the states of the lanes `A` of one warp** by their collectives. -/
structure CollCls (p : Params) (L : Launch) (X : Execution) (A : Nat → Prop)
    (S : ∀ g, (thread p L g).D → Sched.CollShape) (T : Type) where
  /-- The collective a state is at. -/
  tag : ∀ x, (thread p L x).D → Option T
  /-- Whether a collective is of the role, past its entry. -/
  role : T → Prop
  /-- What a state's number of collectives, time and collective satisfy. -/
  cls : Nat → Nat → Nat → Option T → Prop
  at_ : ∀ {x k σ}, A x → Frame.stateAt (thread p L) X x k = some (some σ) →
    (CollAt p L x σ ↔ (tag x σ).isSome = true)
  pos : ∀ {x k σ}, A x → Sched.CollPos (Progress.timed p L) X (CollAt p L) x k σ →
    (tag x σ).isSome = true
  ok : ∀ {x k σ}, A x → Frame.stateAt (thread p L) X x k = some (some σ) →
    cls x (((X.tr x).take k).countP Sched.isWarpColl) (Progress.time p L x σ) (tag x σ)
  order : ∀ {x y N N' t t' a o}, A x → A y → cls x N t (some a) → cls y N' t' o → N' ≤ N →
    t' < t ∨ (N' = N ∧ o = some a ∧ t' = t)
  static : ∀ {x y k k' σ σ' a}, A x → A y → Frame.stateAt (thread p L) X x k = some (some σ) →
    Frame.stateAt (thread p L) X y k' = some (some σ') → tag x σ = some a → tag y σ' = some a →
    (thread p L x).pc σ = (thread p L y).pc σ' ∧ S x σ = S y σ'
  exit : ∀ {x y N t a k pc σ}, A x → A y → cls x N t (some a) →
    Frame.stateAt (thread p L) X y k = some (some σ) → X.get (y, k) = some ⟨pc, .exit⟩ →
    N < ((X.tr y).take k).countP Sched.isWarpColl
  entry : ∀ {x k σ a}, A x → Frame.stateAt (thread p L) X x k = some (some σ) →
    tag x σ = some a → role a → ∃ i d n, σ = (.inr ⟨i, d⟩, n) ∧ ¬ IsEntry i d
  last : ∀ {x k σ e}, A x → X.get (x, k) = some e →
    Frame.stateAt (thread p L) X x k = some (some σ) → ¬ Sched.Unblocking e.kind →
    (thread p L x).next σ e ≠ none ∧ ∀ σ', (thread p L x).next σ e = some (some σ') →
      tag x σ' = none ∨ ∃ a, tag x σ' = some a ∧ role a ∧
        ((∃ inc n i, e.kind = .setMaxReg inc n i) ∨
          ∀ y σy, A y → SameWarp L y x → k + 1 = (X.tr x).length →
            Frame.stateAt (thread p L) X y (X.tr y).length = some (some σy) → tag y σy = some a →
            (X.tr x).countP Sched.isWarpColl = (X.tr y).countP Sched.isWarpColl →
            Step.Released L X y → (∀ i pc, X.get (x, i) ≠ some ⟨pc, .exit⟩) →
            Ready L X (x, k))

/-- **The collectives of two lanes of a warp**, from a classification. -/
theorem warpPair_of_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {A : Nat → Prop}
    {S : ∀ g, (thread p L g).D → Sched.CollShape} {T : Type} (C : CollCls p L X A S T)
    (hs : SameWarp L g h) (hAg : A g) (hAh : A h) :
    Sched.WarpPair m (Progress.timed p L) X (CollAt p L) S g h := by
  have hg := hs.1.1
  have hh := hs.1.2.1
  refine ⟨fun {k k' σ σ'} hP hP' hn => ?_, fun {σ σ'} hσ hcg hσ' hch hn hrel => ?_,
    fun {k pc σ σ'} hσ hcg hσ' he => ?_, fun {σ} hσ hcg hle hno hnn => ?_, fun hph hσ' => ?_⟩
  · -- one position, one static part
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (C.pos hAg hP)
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (C.pos hAh hP')
    have c1 := C.ok hAg hP.1
    have c2 := C.ok hAh hP'.1
    rw [hx] at c1
    rw [hx'] at c2
    have hxx : x' = x := by
      rcases C.order hAg hAh c1 c2 hn.ge with h1 | ⟨-, h1, -⟩
      · rcases C.order hAh hAg c2 c1 hn.le with h2 | ⟨-, h2, -⟩
        · omega
        · exact (Option.some.inj h2).symm
      · exact Option.some.inj h1
    subst hxx
    exact C.static hAg hAh hP.1 hP'.1 hx hx'
  · -- released
    left
    by_contra hnr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((C.at_ hAg hσ).mp hcg)
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp ((C.at_ hAh hσ').mp hch)
    have hlen : 0 < (X.tr h).length := by
      by_contra h0
      exact hnr (Sched.released_nil (List.length_eq_zero_iff.mp
        (show (X.tr h).length = 0 by omega)))
    obtain ⟨e, he⟩ : ∃ e, X.get (h, (X.tr h).length - 1) = some e :=
      ⟨_, List.getElem?_eq_getElem
        (show (X.tr h).length - 1 < (X.tr h).length by omega)⟩
    have hne : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := fun pc f hf => hub ⟨_, pc, f, by rw [he, hf]⟩
    obtain ⟨σ0, hσ0, -⟩ := good_state hp hX he hne (goodR' hp hX hh _)
    have hun : ¬ Sched.Unblocking e.kind := fun hu => hnr (Sched.released_of_unblocking he hu)
    have hσ1 : Frame.stateAt (thread p L) X h ((X.tr h).length - 1 + 1) = some (some σ') := by
      rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega]; exact hσ'
    rw [Frame.stateAt_succ (C := thread p L) (show (X.tr h)[(X.tr h).length - 1]? = some e
        from he), hσ0] at hσ1
    rcases (C.last hAh he hσ0 hun).2 σ' hσ1 with h1 | ⟨a, ha, hr, hcase⟩
    · rw [hx'] at h1; cases h1
    · have c1 := C.ok hAg hσ
      have c2 := C.ok hAh hσ'
      rw [List.take_length, hx] at c1
      rw [List.take_length, ha, hn] at c2
      have hxa : x = a := by
        rcases C.order hAg hAh c1 c2 le_rfl with h1 | ⟨-, h1, -⟩
        · rcases C.order hAh hAg c2 c1 le_rfl with h2 | ⟨-, h2, -⟩
          · omega
          · exact Option.some.inj h2
        · exact (Option.some.inj h1).symm
      subst hxa
      rcases hcase with ⟨inc, nn, i, hk⟩ | hrd
      · obtain ⟨i', d, n, rfl, hE⟩ := C.entry hAg hσ hx hr
        obtain ⟨pc, kd⟩ := e
        simp only at hk
        subst hk
        exact hnr (released_of_setMax hX hh he (not_regWait hp hX hub hs hσ hE hrel))
      · refine hnr ⟨fun _ _ _ _ => ?_⟩
        refine hrd g σ hAg hs (by omega) hσ hx hn hrel fun i pc hi => ?_
        obtain ⟨σi, hσi, -⟩ := good_state hp hX hi (fun _ _ h => by cases h) (goodR' hp hX hh i)
        have h1 := C.exit hAh hAh c2 hσi hi
        have h2 := (List.take_sublist i (X.tr h)).countP_le (p := Sched.isWarpColl)
        omega
  · -- exit
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((C.at_ hAg hσ).mp hcg)
    have c1 := C.ok hAg hσ
    rw [List.take_length, hx] at c1
    exact C.exit hAg hAh c1 hσ' he
  · -- lag
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((C.at_ hAg hσ).mp hcg)
    have c1 := C.ok hAg hσ
    rw [List.take_length, hx] at c1
    cases hσ' : Frame.stateAt (thread p L) X h (X.tr h).length with
    | none => exact absurd hσ' hnn
    | some o =>
      cases o with
      | none => exact absurd hσ' (goodR' hp hX hh _).1
      | some σ' =>
        have c2 := C.ok hAh hσ'
        rw [List.take_length] at c2
        refine lt_of_eq_of_lt (Sched.threadTime_of (M := Progress.timed p L) hσ') ?_
        rcases C.order hAg hAh c1 c2 hle with h1 | ⟨h1, h2, -⟩
        · exact h1
        · exact (hno ⟨h1, σ', hσ', (C.at_ hAh hσ').mpr (by rw [h2]; rfl)⟩).elim
  · -- a stopped lane is released
    by_contra hnr
    obtain ⟨i, σ, hi, h1, h2⟩ := Frame.first_stop (C := thread p L)
      (fun x k hx => (goodR' hp hX hx k).1) hh hσ'
    have hlt : i + 1 = (X.tr h).length := by
      by_contra hne
      obtain ⟨e, he⟩ : ∃ e, X.get (h, i + 1) = some e :=
        ⟨_, List.getElem?_eq_getElem (show i + 1 < (X.tr h).length by omega)⟩
      rcases Frame.firedU (C := thread p L) (fun g hg => thread_sound hp hg) hX he with
        ⟨σ', o, h3, -⟩ | ⟨-, pc, f, rfl⟩
      · rw [h2] at h3; cases h3
      · exact hub ⟨_, pc, f, he⟩
    obtain ⟨e, he⟩ : ∃ e, X.get (h, i) = some e := ⟨_, List.getElem?_eq_getElem hi⟩
    have hun : ¬ Sched.Unblocking e.kind := fun hu => hnr (Sched.released_of_unblocking
      (show X.get (h, (X.tr h).length - 1) = some e by
        rw [show (X.tr h).length - 1 = i by omega]; exact he) hu)
    rw [Frame.stateAt_succ (C := thread p L) (show (X.tr h)[i]? = some e from he), h1] at h2
    exact (C.last hAh he h1 hun).1 h2

end
end CollOfCls

end PTX.Kernels.TmlFa4Fwd.Proof.Top
