-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaRef
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Hw.Tmem.PairProtocol
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Lemmas.V5.NotEvent
public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

/-- `shape_destruct h` (copied from `Lemmas/Flow/Step/SiteShape.lean`, which is Flow-dependent):
split a shape hypothesis into its cases, naming witnesses and substituting equations. -/
meta partial def shapeDestructM (g : Lean.MVarId) (h : Lean.FVarId) :
    Lean.MetaM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.Meta.whnfR (← Lean.instantiateMVars (← h.getType))
  if ty.isAppOfArity ``Or 2 then
    let gs ← g.cases h
    return (← gs.toList.mapM fun sg => do
      let some f := sg.fields[0]? | return [sg.mvarId]
      shapeDestructM sg.mvarId f.fvarId!).flatten
  if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
    let gs ← g.cases h
    let some sg := gs[0]? | return []
    let some f := sg.fields[1]? | return [sg.mvarId]
    return ← shapeDestructM sg.mvarId f.fvarId!
  if let some (_, a, b) := ty.eq? then
    if a.isFVar || b.isFVar then
      try return [← Lean.Meta.subst g h] catch _ => return [g]
  return [g]

elab "mma_destruct " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let fv := (← Lean.Meta.getLocalDeclFromUserName h.getId).fvarId
  Lean.Elab.Tactic.replaceMainGoal (← shapeDestructM (← Lean.Elab.Tactic.getMainGoal) fv)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The MMA machine gives a lane up only on a shuffle that returns no 32-bit word, or on a read
whose value is no 32-bit word. -/
theorem succ_stop {g : Nat} {d : Mma.D} {e : Event} (h : Mma.succ p L g d e = some none) :
    (∃ md a b c r o, e.kind = .shfl md a b c r o ∧ ∀ x, r ≠ .bits 32 x) ∨
      ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧ (∀ x, v ≠ .bits 32 x) ∧
        ((∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) := by
  obtain ⟨pc, k⟩ := e
  obtain ⟨s, v⟩ := d
  cases s <;> simp only [Mma.succ] at h <;> (repeat' split at h) <;>
    simp_all [Mma.word32, Mma.afterTiles]
  all_goals (rintro x rfl; simp at h)


/-- A read at a followed MMA state whose value is ok is a global word read at a scheduler or
request site, or the allocation word's read. -/
theorem read_global {g k : Nat} {e : Event} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e) {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    a.loc.space = .global := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (fun f h => by rw [hk] at h; cases h) hσ
  have hev := Mma.shape hp hat hc hf
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rcases hs with ⟨sk, hs⟩ | hs | hs | hs <;> simp only [Mma.Ev, hs] at hev <;>
    rcases hev with ⟨bs', h⟩ | ⟨f, h⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rfl

/-- **The MMA machine never gives a lane up** on a shuffle that returns a word, when the lane's
global reads return words. -/
theorem keepsAt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hrd : ∀ k e a bs v, X.get (g, k) = some e → e.kind = .rd a bs → a.loc.space = .global →
      rebuild 3 bs = .ok v → ∃ x, v = .bits 32 x) :
    KeepsAt p L X g .mma := by
  intro k d e hσ he hw hn
  rcases d with s | ⟨u, d⟩
  · change ((Mma.S p L g).next s e).map _ = _ at hn
    cases s <;> simp at hn
  · change (Mma.succ p L g d e).map _ = _ at hn
    rcases hx : Mma.succ p L g d e with _ | _ | d' <;> rw [hx] at hn <;> simp at hn
    rcases succ_stop hx with ⟨md, a, b, c, r, o, hk, hr⟩ | ⟨a, bs, v, hk, hv, hr, hs⟩
    · obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      obtain ⟨x, rfl⟩ := hw pc md a b c r o rfl
      exact hr x rfl
    · obtain ⟨x, rfl⟩ := hrd k e a bs v he hk (read_global hp hX he hσ hk hs) hv
      exact hr x rfl


/-- Every shuffle at a followed state of the MMA pipeline machine shuffles a 32-bit word. -/
theorem shfl_word_code (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {pc : Nat} {md : ShflMode} {a : Value} {b c : Nat} {recv : Value} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩) : ∃ x, a = .bits 32 x := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  have hev := Mma.shape hp hat hc hf
  cases hs : d.site <;> simp [Mma.Ev, hs] at hev <;> exact ⟨_, hev.2.1⟩


private theorem start_class : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => decide (opEventClass i.op = .shfl)) = some false := by
  intro s; cases s <;> decide +kernel

/-- The startup part of the MMA warp (`setmaxnreg`, allocation, address write) shuffles
nothing. -/
theorem start_not_shfl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {s : Mma.Start}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩)))
    {pc : Nat} {md : ShflMode} {a : Value} {b c : Nat} {recv : Value} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩) : False := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  have hcl := start_class s
  change kernel.code[s.pc]? = some ins at hc
  rw [hc] at hcl
  simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hcl
  have h := fires_eventClass hf
  revert hcl h
  generalize opEventClass ins.op = cl
  cases cl <;> simp [EventInClass]

/-- **Every shuffle of the MMA warp shuffles a 32-bit word.** -/
theorem shflOperand (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat} :
    ShflOperand p L X g .mma := by
  intro k d pc md a b c recv ok hσ he
  rcases d with s | ⟨u, d⟩
  · exact (start_not_shfl hp hX hσ he).elim
  · exact shfl_word_code hp hX hσ he


/-- A startup election or initialization site. -/
private def isEI : Startup.Site → Bool
  | .elect _ | .init _ => true
  | _ => false

private theorem ei_step {g : Nat} {s s' : Startup.D} {e : Event}
    (h : Startup.succ L g s e = some (some s'))
    (hs : isEI s.site = true → scmpi .ne .b s.x3 0 = false) :
    isEI s'.site = true → scmpi .ne .b s'.x3 0 = false := by
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    simp only [Startup.succ] at h
    split at h
    · rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals simp only [Startup.word32] at h
      all_goals (try omega)
      all_goals split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      all_goals (try (subst h; intro h; cases h))
      split at h <;> (subst h; simp_all [isEI])
    · cases h
  | elect j =>
    have hx := hs rfl
    simp only [Startup.succ] at h
    split at h
    · simp only [Option.some.injEq] at h
      split at h <;> subst h
      · intro _; exact hx
      · simp [Startup.afterBlock, hx]
    · cases h
  | init n =>
    have hx := hs rfl
    simp only [Startup.succ] at h
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · simp [Startup.afterBlock, hx]
    · intro _; exact hx
  | fence => simp only [Startup.succ, Option.some.injEq] at h; subst h; intro h; cases h
  | bar =>
    simp only [Startup.succ, Option.some.injEq] at h; subst h
    unfold Startup.enterOf; intro h; split_ifs at h <;> cases h
  | enter r => simp [Startup.succ] at h


private theorem ei_inv {g : Nat} :
    ∀ k s, Frame.stateAt (ctl p L) X g k = some (some (.inl s)) →
      isEI s.site = true → scmpi .ne .b s.x3 0 = false := by
  intro k
  induction k with
  | zero =>
    intro s h
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h; intro h; cases h
  | succ k ih =>
    intro s h
    rcases step_of h with ⟨-, h'⟩ | ⟨σ, e, hσ, -, hn⟩
    · exact ih s h'
    · rcases σ with s0 | ⟨i, d⟩
      · rw [br_next_inl] at hn
        rcases hs : (Startup.code p L g).next s0 e with _ | _ | s1 <;> rw [hs] at hn <;>
          simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hn
        unfold SiteMachine.enter at hn
        split at hn
        · cases hn
        · simp only [Sum.inl.injEq] at hn
          subst hn
          exact ei_step hs (ih s0 hσ)
      · exact (br_next_inr_inl hn).elim

/-- **A startup election is warp 0's**: the other warps branch past the elections and
initializations on their warp index. -/
theorem start_elect_warp0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) {e : Event}
    (he : X.get (g, k) = some e) {mk inst ld : Nat} (hk : e.kind = .elect mk inst ld) :
    warp L g = 0 := by
  have hE := start_ev hp hX he (fun f h => by rw [hk] at h; cases h) hσ
  have hw := words hp hX hg hσ
  cases hs : s.site with
  | elect j =>
    have hx := ei_inv k s hσ (by rw [hs]; rfl)
    rw [hw.2.2.1 (by rw [hs]; intro j h; cases h)] at hx
    have hb := hp.block
    have hlt : warp L g < 16 := by
      have := Nat.mod_lt g (show 0 < L.block by omega); unfold warp; omega
    revert hx
    generalize warp L g = w at hlt ⊢
    interval_cases w <;> decide
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;> simp only [Startup.Ev, hs] at hE
    all_goals (try omega)
    all_goals (obtain ⟨_, _, h⟩ := hE; rw [hk] at h; cases h)
  | init n =>
    simp only [Startup.Ev, hs] at hE
    rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [hk] at h <;> cases h
  | fence => simp only [Startup.Ev, hs] at hE; rw [hk] at hE; cases hE
  | bar => simp only [Startup.Ev, hs] at hE; rw [hk] at hE; cases hE
  | enter r =>
    have := inl_exit (R := roleCtl p L) hσ
    simp [exit, hs] at this


/-! ## Counts along the trace -/

/-- A class with an event in a trace prefix has one at an index below. -/
theorem exists_of_countP_pos {g k : Nat} {f : Event → Bool}
    (h : 0 < ((X.tr g).take k).countP f) : ∃ j < k, ∃ e, X.get (g, j) = some e ∧ f e = true := by
  obtain ⟨e, hm, hf⟩ := List.countP_pos_iff.mp h
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  simp only [List.length_take] at hj
  refine ⟨j, by omega, e, ?_, hf⟩
  change (X.tr g)[j]? = some e
  rw [← hje, List.getElem_take]
  exact List.getElem?_eq_getElem _

/-- **A count that has passed `t` passed it at an event of its class**: the `t`-th event of a
class in a trace prefix. -/
theorem exists_nth {g k t : Nat} {f : Event → Bool} (h : t < ((X.tr g).take k).countP f) :
    ∃ j < k, ((X.tr g).take j).countP f = t ∧ ∃ e, X.get (g, j) = some e ∧ f e = true := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ := get_of_lt (X := X) hk
      rw [countP_succ he] at h
      by_cases ht : t < ((X.tr g).take k).countP f
      · obtain ⟨j, hj, h1, h2⟩ := ih ht
        exact ⟨j, by omega, h1, h2⟩
      · split at h
        · exact ⟨k, by omega, by omega, e, he, by assumption⟩
        · omega
    · rw [List.take_of_length_le (by omega)] at h
      obtain ⟨j, hj, h1, h2⟩ := ih (by rwa [List.take_of_length_le (by omega)])
      exact ⟨j, by omega, h1, h2⟩

theorem cls_acquire {g : Nat} (l : Loc) : Mma.cls L g (.acquire l) = okPoll l := by
  funext ⟨pc, k⟩; cases k <;> try rfl

theorem cls_commit {g : Nat} (l : Loc) : Mma.cls L g (.commit l) = commitsTo l := by
  funext ⟨pc, k⟩; cases k <;> try rfl

theorem cls_mma {g : Nat} : Mma.cls L g .mma = Iface.isMmaEv := by
  funext ⟨pc, k⟩; cases k <;> try rfl

/-- **The elections of a lane all return one leader** (`ElectOk`): a lane that has won a
full-mask election wins every full-mask election, and one that has lost one loses every one. -/
theorem elect_same (hX : Consistent L kernel Assumptions.all m X) {g i j : Nat} {pc pc' inst inst'
    ld ld' : Nat} (hg : g < L.threads) (hi : X.get (g, i) = some ⟨pc, .elect 4294967295 inst ld⟩)
    (hj : X.get (g, j) = some ⟨pc', .elect 4294967295 inst' ld'⟩) : ld = ld' :=
  hX.elect.2.2 (g, i) (g, j) pc pc' 4294967295 inst inst' ld ld' hi hj ⟨⟨hg, hg, rfl⟩, rfl⟩

/-- Two lanes of one warp that each won a full-mask election are the same lane. -/
theorem won_same (hX : Consistent L kernel Assumptions.all m X) {g h i j : Nat}
    {pc pc' inst inst' : Nat} (hw : SameWarp L g h)
    (hi : X.get (g, i) = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩)
    (hj : X.get (h, j) = some ⟨pc', .elect 4294967295 inst' (laneOf L h)⟩) : g = h := by
  have hl := hX.elect.2.2 (g, i) (h, j) pc pc' 4294967295 inst inst' _ _ hi hj hw
  obtain ⟨⟨-, -, hc⟩, hw'⟩ := hw
  unfold laneOf at hl
  have h1 := Nat.div_add_mod g L.block
  have h2 := Nat.div_add_mod h L.block
  have h3 := Nat.div_add_mod (g % L.block) 32
  have h4 := Nat.div_add_mod (h % L.block) 32
  have h5 : g % L.block % 32 = g % L.block - 32 * (g % L.block / 32) := by omega
  have h6 : h % L.block % 32 = h % L.block - 32 * (h % L.block / 32) := by omega
  rw [← hc] at h2
  rw [← hw'] at h4
  omega

/-- An event of class `won`/`lost` is a full-mask election with the lane as leader / not. -/
private theorem cls_elect {g : Nat} {e : Event} {c : Mma.Cnt} (hc : c = .won ∨ c = .lost)
    (h : Mma.cls L g c e = true) : ∃ pc inst ld, e = ⟨pc, .elect 4294967295 inst ld⟩ ∧
      (c = .won → ld = laneOf L g) ∧ (c = .lost → ld ≠ laneOf L g) := by
  obtain ⟨pc, k⟩ := e
  rcases hc with rfl | rfl <;> cases k <;> simp [Mma.cls] at h <;> obtain ⟨rfl, h⟩ := h <;>
    exact ⟨pc, _, _, rfl, by simp [h]⟩

/-- **The lane's elections continue as they began** (the `ExpectElect` of the counts). -/
theorem expect_elect (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e)
    (hmask : ∀ mk inst ld, e.kind = .elect mk inst ld → mk = 4294967295) :
    ∀ mk inst ld, e.kind = .elect mk inst ld →
      (0 < ((X.tr g).take k).countP (Mma.cls L g .won) → ld = laneOf L g) ∧
      (0 < ((X.tr g).take k).countP (Mma.cls L g .lost) → ld ≠ laneOf L g) := by
  intro mk inst ld hk
  have hm := hmask mk inst ld hk
  subst hm
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, -, e', hj, hc⟩ := exists_of_countP_pos h
    obtain ⟨pc', inst', ld', rfl, hw, -⟩ := cls_elect (.inl rfl) hc
    rw [elect_same hX hg he hj, hw rfl]
  · obtain ⟨j, -, e', hj, hc⟩ := exists_of_countP_pos h
    obtain ⟨pc', inst', ld', rfl, -, hl⟩ := cls_elect (.inr rfl) hc
    rw [elect_same hX hg he hj]; exact hl rfl

/-- The startup part's hand-off state is never a resting state: `enter` enters the pipeline. -/
theorem not_enter {g k : Nat} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .enter⟩))) : False := by
  have := lift (R := roleCtl p L) (i := .mma) (fun d _ => d ≠ .inl .enter)
    (fun _ _ _ _ _ _ => by simp [SiteMachine.enter, Mma.S,
      Mma.Start.exit])
    (fun k d e d' _ _ _ hn => by
      rcases d with s | ⟨u, d⟩
      · change ((Mma.S p L g).next s e).map _ = _ at hn
        cases s <;> simp only [Mma.S, Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at hn <;> subst hn <;>
          (try split) <;> simp [SiteMachine.enter, Mma.Start.exit]
      · change (Mma.succ p L g d e).map _ = _ at hn
        rcases hx : Mma.succ p L g d e with _ | _ | d1 <;> rw [hx] at hn <;>
          simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
        subst hn; simp) k _ hk hσ
  exact this rfl

/-- The instruction classes of the MMA warp's startup sites. -/
private theorem start_class' : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => opEventClass i.op) =
      some (if s = .set then .setMaxReg else if s = .enter then .barSync else .tcAlloc) := by
  intro s; cases s <;> decide +kernel

/-- **The events of the MMA warp's startup part**: its `setmaxnreg`, then the allocation's request
and (lane 0) its address write. -/
theorem start_kind' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {s : Mma.Start}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩))) {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    (s = .set ∧ ∃ inc n t, e.kind = .setMaxReg inc n t) ∨
      (s ≠ .set ∧ ((∃ grp dst r, e.kind = .tc (.resource grp dst r)) ∨
        ∃ a bs, e.kind = .wr a bs)) := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hne : s ≠ .enter := by rintro rfl; exact not_enter (by omega) hσ
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX he hub hσ
  have hcl := start_class' s
  change kernel.code[s.pc]? = some ins at hc
  rw [hc] at hcl
  simp only [Option.map_some, Option.some.injEq] at hcl
  have h := fires_eventClass hf
  rw [hcl] at h
  obtain ⟨pc, kd⟩ := e
  simp only at hub h ⊢
  cases s <;> simp only [reduceCtorEq, ↓reduceIte, ne_eq, not_false_eq_true, true_and,
    false_and, false_or] at h hne ⊢ <;> cases kd
  all_goals first
    | (simp_all [EventInClass]; done)
    | (rename_i tk; cases tk <;> simp_all [EventInClass])

/-- The kinds of the MMA pipeline machine's events. -/
@[expose] def CodeKind (k : Kind) : Prop :=
  k = .bar 2 (some 416) .sync ∨ (∃ a bs, k = .rd a bs) ∨
    (∃ md a b c r o, k = .shfl md a b c r o) ∨ (∃ mk a b, k = .vote mk a b) ∨
    (∃ l par ok sc, k = .wait l par ok true sc) ∨ (∃ i ld, k = .elect 4294967295 i ld) ∨
    (∃ d s acc ms, k = .tc (.mma d s acc ms)) ∨ (∃ sp, k = .tc (.commit sp)) ∨
    (∃ dst act, k = .tc (.resource .one dst act)) ∨ k = .exit ∨ ∃ f, k = .ub f

theorem ev_kind {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) : CodeKind e.kind := by
  unfold CodeKind
  obtain ⟨pc, k⟩ := e
  cases hs : d.site <;> simp only [Mma.Ev, hs] at hev <;> mma_destruct hev
  all_goals (subst_vars; simp)

/-- The kinds of the MMA warp's events: the startup part's and the pipeline's. -/
@[expose] def MmaKind (k : Kind) : Prop :=
  (∃ inc n t, k = .setMaxReg inc n t) ∨ (∃ grp dst r, k = .tc (.resource grp dst r)) ∨
    (∃ a bs, k = .wr a bs) ∨ CodeKind k

/-- **The event at an MMA state is the startup part's or the pipeline's** (`Mma.Ev`). -/
theorem role_event (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {d : (roleCtl p L g .mma).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩))) {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    (∃ s, d = .inl s ∧ ((s = .set ∧ ∃ inc n t, e.kind = .setMaxReg inc n t) ∨
      (s ≠ .set ∧ ((∃ grp dst r, e.kind = .tc (.resource grp dst r)) ∨
        ∃ a bs, e.kind = .wr a bs)))) ∨
    ∃ c : Mma.D, d = .inr ⟨(), c⟩ ∧ Mma.Ev p L g c e := by
  rcases d with s | ⟨u, c⟩
  · exact .inl ⟨s, rfl, start_kind' hp hX hσ he hub⟩
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
    exact .inr ⟨c, rfl, Mma.shape hp hat hc hf⟩

/-- The kind of an event at an MMA state. -/
theorem role_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hq : InRole p L X g k .mma) {e : Event} (he : X.get (g, k) = some e) :
    MmaKind e.kind := by
  obtain ⟨-, d, hσ⟩ := hq
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    exact .inr (.inr (.inr (by rw [hf]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr ⟨f, rfl⟩))))))))))))
  rcases role_event hp hX hσ he (fun f h => hub ⟨f, h⟩) with
    ⟨s, -, ⟨-, h⟩ | ⟨-, h | h⟩⟩ | ⟨c, -, hev⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (ev_kind hev)))

set_option hygiene false in
/-- An event of an MMA kind is none of the kinds the other roles' rows exclude. -/
macro "kind_tac" : tactic => `(tactic| (
  unfold MmaKind CodeKind at hK
  rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp_all))


/-- **A commit site is entered only from its election, won.** -/
theorem succ_to_cm {g : Nat} {d d' : Mma.D} {e : Event} {c : Fin 12}
    (hn : Mma.succ p L g d e = some (some d')) (hs : d'.site = .cm c) :
    d.site = .ce c ∧ ∃ mk inst, e.kind = .elect mk inst (laneOf L g) := by
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, k⟩ := e
  have h1 : ∀ late (d : Mma.D) gx cur, (Mma.scanExit p late d gx cur).site ≠ .cm c := by
    intro late d gx cur; unfold Mma.scanExit; split <;> simp
  have h2 : ∀ late (d : Mma.D) grp acc, (Mma.loopHead p L g late d grp acc).site ≠ .cm c := by
    intro late d grp acc; unfold Mma.loopHead; split
    · exact h1 _ _ _ _
    · split <;> simp
  have h3 : ∀ sk (d : Mma.D) x, (Mma.afterTotal p L g sk d x).site ≠ .cm c := by
    intro sk d x; unfold Mma.afterTotal; cases sk <;> simp only <;> split <;>
      first | exact h1 _ _ _ _ | exact h2 _ _ _ _
  have h4 : ∀ late (d : Mma.D), (Mma.passStart p L g late d).site ≠ .cm c := by
    intro late d; unfold Mma.passStart; split <;> split <;> simp
  have h5 : ∀ (d : Mma.D) c', (Mma.ceNext p L g d c').site ≠ .cm c := by
    intro d c'
    fin_cases c' <;> simp only [Mma.ceNext, Mma.enterLoop, Mma.loopEnd] <;> (try split) <;>
      first | exact h4 _ _ | simp
  have h6 : ∀ k, Mma.wtNext k ≠ .cm c := by intro k; fin_cases k <;> simp [Mma.wtNext]
  have h7 : ∀ k, Mma.shNext k ≠ .cm c := by intro k; fin_cases k <;> simp [Mma.shNext]
  have h8 : ∀ b, Mma.qkDone b ≠ .cm c := by intro b; fin_cases b <;> simp [Mma.qkDone]
  have h9 : ∀ b, Mma.pvDone b ≠ .cm c := by intro b; fin_cases b <;> simp [Mma.pvDone]
  have h10 : ∀ (d a : Mma.D) x, Mma.afterTiles p L g d x = some a → a.site ≠ .cm c := by
    intro d a x h; simp only [Mma.afterTiles] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; split <;> simp
      · cases h
    · cases h
  cases site <;> simp only [Mma.succ] at hn <;> (repeat' split at hn) <;>
    (try simp only [Mma.word32, Option.some.injEq, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals first
    | (subst hn; simp_all)
    | (obtain ⟨a, ha, rfl⟩ := hn; exact absurd hs (h10 _ _ _ ha))

/-- **The event before a commit is the lane's won election at the commit's election site.** -/
theorem prev_cm {g k : Nat} (hk : k < (X.tr g).length) {d : Mma.D} {c : Fin 12}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hs : d.site = .cm c) :
    ∃ j, j + 1 = k ∧ ∃ d0 : Mma.D, d0.site = .ce c ∧
      Frame.stateAt (ctl p L) X g j = some (some (.inr ⟨.mma, .inr ⟨(), d0⟩⟩)) ∧
      ∃ pc mk inst, X.get (g, j) = some ⟨pc, .elect mk inst (laneOf L g)⟩ := by
  rcases k with _ | j
  · rw [stateAt_zero_br] at hσ; simp at hσ
  rcases step_of hσ with ⟨hl, -⟩ | ⟨σ, e, hσ0, he, hn⟩
  · omega
  refine ⟨j, rfl, ?_⟩
  rcases σ with s | ⟨i, d0⟩
  · obtain ⟨s', -, -, hd⟩ := br_next_inl_inr hn
    cases hd
  · obtain ⟨rfl, hn'⟩ := br_next_inr_some hn
    rcases d0 with s0 | ⟨u, d0⟩
    · change ((Mma.S p L g).next s0 e).map _ = _ at hn'
      cases s0 <;> simp only [Mma.S, Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at hn' <;> (try split at hn') <;>
        simp [SiteMachine.enter, Mma.Start.exit] at hn' <;> subst hn' <;> simp_all
    · change (Mma.succ p L g d0 e).map _ = _ at hn'
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn' <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn'
      cases hn'
      obtain ⟨h1, mk, inst, hk⟩ := succ_to_cm hx hs
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      exact ⟨d0, h1, hσ0, pc, mk, inst, he⟩

/-- The sites the end of the warp (and its first barrier) are entered from. -/
@[expose] def EndPred (s s' : Mma.Site) : Prop :=
  s' ≠ .bar1 ∧ (s' = .ldAlloc → s = .bar1) ∧ (∀ l, s' = .bar2 l → s = .relinq l) ∧
    (∀ l, s' = .dealloc l → s = .bar2 l) ∧ (∀ l, s' = .exit l → s = .dealloc l)

/-- Sites no helper of the machine produces. -/
private def NotEnd (s : Mma.Site) : Prop :=
  s ≠ .bar1 ∧ s ≠ .ldAlloc ∧ (∀ l, s ≠ .bar2 l) ∧ (∀ l, s ≠ .dealloc l) ∧ ∀ l, s ≠ .exit l

private theorem notEnd_pred {s s' : Mma.Site} (h : NotEnd s') : EndPred s s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, fun h => absurd h h2, fun l h => absurd h (h3 l), fun l h => absurd h (h4 l),
    fun l h => absurd h (h5 l)⟩

private theorem ne_scanExit (late : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    NotEnd (Mma.scanExit p late d gx cur).site := by
  unfold Mma.scanExit; split <;> simp [NotEnd]

private theorem ne_loopHead (late : Bool) (d : Mma.D) (grp acc : BitVec 64) {g : Nat} :
    NotEnd (Mma.loopHead p L g late d grp acc).site := by
  unfold Mma.loopHead; split
  · exact ne_scanExit _ _ _ _
  · split <;> simp [NotEnd]

private theorem ne_afterTotal (sk : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) {g : Nat} :
    NotEnd (Mma.afterTotal p L g sk d x).site := by
  unfold Mma.afterTotal; cases sk <;> simp only <;> split <;>
    first | exact ne_scanExit _ _ _ _ | exact ne_loopHead _ _ _ _

private theorem ne_passStart (late : Bool) (d : Mma.D) {g : Nat} :
    NotEnd (Mma.passStart p L g late d).site := by
  unfold Mma.passStart; split <;> split <;> simp [NotEnd]

private theorem ne_ceNext (d : Mma.D) (c' : Fin 12) {g : Nat} :
    NotEnd (Mma.ceNext p L g d c').site := by
  fin_cases c' <;> simp only [Mma.ceNext, Mma.enterLoop, Mma.loopEnd] <;> (try split) <;>
    first | exact ne_passStart _ _ | simp [NotEnd]

private theorem ne_wtNext (k : Fin 10) : NotEnd (Mma.wtNext k) := by
  fin_cases k <;> simp [NotEnd, Mma.wtNext]
private theorem ne_shNext (k : Fin 14) : NotEnd (Mma.shNext k) := by
  fin_cases k <;> simp [NotEnd, Mma.shNext]
private theorem ne_qkDone (b : Fin 4) : NotEnd (Mma.qkDone b) := by
  fin_cases b <;> simp [NotEnd, Mma.qkDone]
private theorem ne_pvDone (b : Fin 4) : NotEnd (Mma.pvDone b) := by
  fin_cases b <;> simp [NotEnd, Mma.pvDone]
private theorem ne_afterTiles {g : Nat} {d a : Mma.D} {x : BitVec 64}
    (h : Mma.afterTiles p L g d x = some a) : NotEnd a.site := by
  simp only [Mma.afterTiles] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> simp [NotEnd]
    · cases h
  · cases h

private def grp : Mma.Site → Nat
  | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => 0
  | .wt _ | .sh _ | .eq _ | .qk _ _ | .ep _ | .pv _ _ | .mw _ _ => 1
  | .ce _ | .cm _ => 2
  | .bar1 | .ldAlloc => 3
  | .bcast => 6
  | .q0 | .q1 | .uk => 4
  | _ => 5

set_option hygiene false in
macro "end_tac" _n:num : tactic => `(tactic| (
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, k⟩ := e
  cases site <;> simp only [grp] at hgr <;> (try omega) <;> simp only [Mma.succ] at hn <;>
    (repeat' split at hn) <;>
    (try simp only [Mma.word32, Option.some.injEq, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals first
    | (obtain ⟨a, ha, rfl⟩ := hn; exact notEnd_pred (ne_afterTiles ha))
    | skip
  all_goals (try subst hn)
  all_goals first
    | (simp only [EndPred]; simp; done)
    | (refine notEnd_pred ?_; first
        | apply ne_scanExit | apply ne_loopHead | apply ne_afterTotal
        | apply ne_passStart | apply ne_ceNext | apply ne_wtNext | apply ne_shNext
        | apply ne_qkDone | apply ne_pvDone)))

private theorem succ_end0 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 0) :
    EndPred d.site d'.site := by end_tac 0

private theorem succ_end1 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 1) :
    EndPred d.site d'.site := by end_tac 1

private theorem succ_end2 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 2) :
    EndPred d.site d'.site := by end_tac 2

private theorem succ_end3 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 3) :
    EndPred d.site d'.site := by end_tac 3

private theorem succ_end4 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 4) :
    EndPred d.site d'.site := by end_tac 4

private theorem succ_end5 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 5) :
    EndPred d.site d'.site := by end_tac 5

private theorem succ_end6 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 6) :
    EndPred d.site d'.site := by
  obtain ⟨site, v⟩ := d
  cases site <;> simp only [grp] at hgr <;> (try omega)
  simp only [Mma.succ] at hn
  split at hn
  · simp only [Mma.word32] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn; exact notEnd_pred (ne_passStart _ _)
    · cases hn
  · cases hn

/-- **How the end of the warp is entered.** -/
theorem succ_end {g : Nat} {d d' : Mma.D} {e : Event} (hn : Mma.succ p L g d e = some (some d')) :
    EndPred d.site d'.site := by
  have : grp d.site < 7 := by unfold grp; split <;> omega
  rcases (by omega : grp d.site = 0 ∨ grp d.site = 1 ∨ grp d.site = 2 ∨ grp d.site = 3 ∨
    grp d.site = 4 ∨ grp d.site = 5 ∨ grp d.site = 6) with h | h | h | h | h | h | h
  · exact succ_end0 hn h
  · exact succ_end1 hn h
  · exact succ_end2 hn h
  · exact succ_end3 hn h
  · exact succ_end4 hn h
  · exact succ_end5 hn h
  · exact succ_end6 hn h


private theorem ta_scanExit (late : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    (Mma.scanExit p late d gx cur).v.ta = d.v.ta := by
  unfold Mma.scanExit; split <;> rfl

private theorem ta_loopHead (late : Bool) (d : Mma.D) (grp acc : BitVec 64) {g : Nat} :
    (Mma.loopHead p L g late d grp acc).v.ta = d.v.ta := by
  unfold Mma.loopHead; split
  · exact ta_scanExit _ _ _ _
  · split <;> rfl

private theorem ta_afterTotal (sk : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) {g : Nat} :
    (Mma.afterTotal p L g sk d x).v.ta = d.v.ta := by
  unfold Mma.afterTotal; cases sk <;> simp only <;> split <;>
    first | exact ta_scanExit _ _ _ _ | exact ta_loopHead _ _ _ _

private theorem ta_passStart (late : Bool) (d : Mma.D) {g : Nat} :
    (Mma.passStart p L g late d).v.ta = d.v.ta := by
  unfold Mma.passStart; split <;> split <;> rfl

private theorem ta_setS (v : Mma.V) (x : BitVec 64) (k : Fin 14) : (Mma.setS v x k).ta = v.ta := by
  fin_cases k <;> rfl

private theorem ta_ceNext (d : Mma.D) (c : Fin 12) {g : Nat} :
    (Mma.ceNext p L g d c).v.ta = d.v.ta := by
  fin_cases c <;> simp only [Mma.ceNext, Mma.enterLoop, Mma.loopEnd] <;> (try split) <;>
    first | exact ta_passStart _ _ | rfl

private theorem ta_afterTiles {g : Nat} {d a : Mma.D} {x : BitVec 64}
    (h : Mma.afterTiles p L g d x = some a) : a.v.ta = d.v.ta := by
  simp only [Mma.afterTiles] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> rfl
    · cases h
  · cases h

set_option hygiene false in
macro "ta_tac" : tactic => `(tactic| (
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, k⟩ := e
  cases site <;> simp only [grp] at hgr <;> (try omega) <;> simp only [Mma.succ] at hn <;>
    (repeat' split at hn) <;>
    (try simp only [Mma.word32, Option.some.injEq, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals first
    | (obtain ⟨a, ha, rfl⟩ := hn; exact ta_afterTiles ha)
    | skip
  all_goals (try subst hn)
  all_goals first
    | rfl
    | (simp at hs; done)
    | apply ta_scanExit | apply ta_loopHead | apply ta_afterTotal
    | apply ta_passStart | apply ta_ceNext | exact ta_setS _ _ _))

private theorem succ_ta0 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 0) :
    d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta1 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 1) :
    d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta2 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 2) :
    d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta3 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 3)
    (hs : d.site ≠ .ldAlloc) : d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta4 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 4) :
    d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta5 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 5) :
    d'.v.ta = d.v.ta := by ta_tac

private theorem succ_ta6 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : grp d.site = 6) :
    d'.v.ta = d.v.ta := by
  obtain ⟨site, v⟩ := d
  cases site <;> simp only [grp] at hgr <;> (try omega)
  simp only [Mma.succ] at hn
  split at hn
  · simp only [Mma.word32] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn; exact ta_passStart _ _
    · cases hn
  · cases hn

/-- **The allocation word read at `ldAlloc` is kept to the end.** -/
theorem succ_ta {g : Nat} {d d' : Mma.D} {e : Event} (hn : Mma.succ p L g d e = some (some d'))
    (hs : d.site ≠ .ldAlloc) : d'.v.ta = d.v.ta := by
  have : grp d.site < 7 := by unfold grp; split <;> omega
  rcases (by omega : grp d.site = 0 ∨ grp d.site = 1 ∨ grp d.site = 2 ∨ grp d.site = 3 ∨
    grp d.site = 4 ∨ grp d.site = 5 ∨ grp d.site = 6) with h | h | h | h | h | h | h
  · exact succ_ta0 hn h
  · exact succ_ta1 hn h
  · exact succ_ta2 hn h
  · exact succ_ta3 hn h hs
  · exact succ_ta4 hn h
  · exact succ_ta5 hn h
  · exact succ_ta6 hn h

/-- The end of the pipeline: the stage-1 O commit's election and after. -/
@[expose] def Late (s : Mma.Site) : Prop :=
  s = .ce 10 ∨ s = .cm 10 ∨ s = .ce 11 ∨ s = .cm 11 ∨ s.late = true

/-- **The end of the pipeline is closed under the machine's steps.** -/
theorem late_step {g : Nat} {d d' : Mma.D} {e : Event} (hn : Mma.succ p L g d e = some (some d'))
    (hl : Late d.site) : Late d'.site := by
  obtain ⟨site, v⟩ := d
  unfold Late at hl ⊢
  have hS : ∀ late (d : Mma.D) gx cur, late = true →
      (Mma.scanExit p late d gx cur).site.late = true := by
    intro late d gx cur h; subst h; unfold Mma.scanExit; split <;> rfl
  have hH : ∀ late (d : Mma.D) grp acc, late = true →
      (Mma.loopHead p L g late d grp acc).site.late = true := by
    intro late d grp acc h; subst h; unfold Mma.loopHead; split
    · exact hS _ _ _ _ rfl
    · split <;> rfl
  have hT : ∀ sk (d : Mma.D) x, Mma.scanLate sk = true →
      (Mma.afterTotal p L g sk d x).site.late = true := by
    intro sk d x h; unfold Mma.afterTotal; cases sk <;> simp [Mma.scanLate] at h ⊢ <;> split <;>
      first | exact hS _ _ _ _ rfl | exact hH _ _ _ _ rfl
  have hP : ∀ (d : Mma.D), (Mma.passStart p L g true d).site.late = true := by
    intro d; unfold Mma.passStart; simp only [↓reduceIte]; split <;> rfl
  rcases hl with h | h | h | h | h <;> simp only at h
  · subst h; simp only [Mma.succ] at hn; split at hn
    · simp only [Option.some.injEq] at hn; subst hn; split <;> simp [Mma.ceNext]
    · cases hn
  · subst h; simp only [Mma.succ, Option.some.injEq] at hn; subst hn; simp [Mma.ceNext]
  · subst h; simp only [Mma.succ] at hn; split at hn
    · simp only [Option.some.injEq] at hn; subst hn; split
      · simp
      · exact .inr (.inr (.inr (.inr (hP _))))
    · cases hn
  · subst h; simp only [Mma.succ, Option.some.injEq] at hn; subst hn
    exact .inr (.inr (.inr (.inr (hP _))))
  · refine .inr (.inr (.inr (.inr ?_)))
    cases site <;> simp only [Mma.Site.late, Bool.false_eq_true] at h <;>
      simp only [Mma.succ] at hn <;>
      (repeat' split at hn) <;>
      (try simp only [Mma.word32, Option.some.injEq, reduceCtorEq] at hn) <;>
      (repeat' split at hn) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals first
      | (subst hn; first | rfl | exact hT _ _ _ (by assumption) |
          simpa [Mma.scAt, Mma.Site.late] using h)

/-- The object `b` of the lane's CTA is the MMA ledger's barrier at its offset. -/
theorem loc_bl {g : Nat} (b : Iface.Mb) : b.loc L (Iface.cta L g) = Mma.bl L g b.off := rfl

theorem polls_cnt {g k : Nat} (b : Iface.Mb) :
    Iface.polls L X g k b =
      ((X.tr g).take k).countP (Mma.cls L g (.acquire (Mma.bl L g b.off))) := by
  rw [cls_acquire]; rfl

theorem commits_cnt {g k : Nat} (b : Iface.Mb) :
    Iface.commits L X g k b =
      ((X.tr g).take k).countP (Mma.cls L g (.commit (Mma.bl L g b.off))) := by
  rw [cls_commit]; rfl


/-! ## The ledger along the trace -/

/-- The lane's ledger counts before its event `k` (barrier events uncounted: the reference
invariant does not read them). -/
@[expose] def cntOf (L : Launch) (X : Execution) (g k : Nat) (c : Mma.Cnt) : Nat :=
  if c = .bar then 0 else ((X.tr g).take k).countP (Mma.cls L g c)

/-- No event of the lane before its event `k` is undefined behaviour. -/
@[expose] def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

theorem cntOf_succ {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (c : Mma.Cnt)
    (hc : c ≠ .bar) :
    cntOf L X g (k + 1) c = SiteMachine.bump (Mma.cls L g) (cntOf L X g k) e c := by
  simp only [cntOf, hc, ite_false, SiteMachine.bump]; exact countP_succ he _

theorem rq_congr {g : Nat} {s : Mma.Site} {v : Mma.V} {n n' : Mma.Cnt → Nat} {r : Nat}
    {w : Bool} (h : TraceMma.RQ p L g s v n r w) (hn : ∀ c, c ≠ .bar → n' c = n c) :
    TraceMma.RQ p L g s v n' r w := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  refine ⟨⟨Q.pre, Q.regs, Q.loop, Q.tail, fun o => ?_, fun o => ?_, ?_, ?_, Q.ps⟩, h1, h2, ?_⟩
  · rw [hn _ (by simp)]; exact Q.acq o
  · rw [hn _ (by simp)]; exact Q.com o
  · rw [hn _ (by simp)]; exact Q.won
  · rw [hn _ (by simp)]; exact Q.lost
  · rw [hn _ (by simp)]; exact h3

theorem rc_congr {g : Nat} {s : Mma.Site} {v : Mma.V} {n n' : Mma.Cnt → Nat}
    (h : TraceMma.RC p L g s v n) (hn : ∀ c, c ≠ .bar → n' c = n c) :
    TraceMma.RC p L g s v n' := by
  obtain ⟨r, w, hQ⟩ := h
  exact ⟨r, w, rq_congr hQ hn⟩

theorem ref_congr {g : Nat} {d : Mma.D} {n n' : Mma.Cnt → Nat}
    (h : TraceMma.Ref p L g d n) (hn : ∀ c, c ≠ .bar → n' c = n c) :
    TraceMma.Ref p L g d n' := by
  obtain ⟨r, w, hQ, hW⟩ := h
  exact ⟨r, w, rq_congr hQ hn, hW⟩

/-- The MMA warp's elections are full-mask ones. -/
theorem ev_elect_mask {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    {mk inst ld : Nat} (hk : e.kind = .elect mk inst ld) : mk = 4294967295 := by
  have h := ev_kind hev
  rw [hk] at h
  unfold CodeKind at h
  rcases h with h | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;>
    simp only [reduceCtorEq, Kind.elect.injEq] at h
  exact h.1

/-- The warp of a lane at an MMA state is 12. -/
theorem warp_of_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {d : (roleCtl p L g .mma).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩))) : warp L g = 12 := by
  have h := no_stub hp hX hg hσ
  unfold Role.ofWarp at h
  split_ifs at h; omega

/-- The startup's events count in no class of the MMA ledger. -/
theorem start_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g j : Nat}
    (hg : g < L.threads) (hw : warp L g ≠ 0) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g j = some (some (.inl s))) {e : Event}
    (he : X.get (g, j) = some e) (c : Mma.Cnt) (hc : c ≠ .bar) : Mma.cls L g c e = false := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf
    cases c <;> rfl
  have hk := TraceStart.start_kind hp hX hg he (fun f h => hub ⟨f, h⟩) ⟨s, hσ⟩
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  rcases hk with ⟨_, _, _, _, _, _, rfl⟩ | ⟨inst, ld, rfl⟩ | ⟨_, rfl, -⟩ | rfl | rfl
  · cases c <;> rfl
  · exact absurd (start_elect_warp0 hp hX hg hσ he rfl) hw
  · cases c <;> rfl
  · cases c <;> rfl
  · cases c <;> simp_all [Mma.cls]

/-- The startup machine's events count in no class of the MMA ledger. -/
theorem s_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {s : Mma.Start} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩)))
    {e : Event} (he : X.get (g, k) = some e) (c : Mma.Cnt) (hc : c ≠ .bar) :
    Mma.cls L g c e = false := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf
    cases c <;> rfl
  obtain ⟨pc, kd⟩ := e
  rcases start_kind' hp hX hσ he (fun f h => hub ⟨f, h⟩) with
    ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> simp only at h <;> subst h <;>
    cases c <;> rfl

/-- The ledger at the lane's entry into the MMA role. -/
theorem cnt_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hw : warp L g ≠ 0) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) (c : Mma.Cnt) :
    cntOf L X g (k + 1) c = 0 := by
  unfold cntOf
  split
  · rfl
  rename_i hc
  apply countP_zero
  intro j hj e he
  obtain ⟨s', hσ'⟩ := inl_le (R := roleCtl p L) hσ (Nat.le_of_lt_succ hj)
  exact start_cls hp hX hg hw hσ' he c hc

/-- **The ledger invariant** of an MMA state `d` before event `k`: none at the startup part;
the reference counts (`RC`) in the pipeline, and the reference invariant with its broadcast words
(`Ref`) when the lane's broadcasts deliver their operands (`hR`). -/
@[expose] def LedInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (R : Prop) :
    Mma.Start ⊕ (Σ _ : Unit, Mma.D) → Nat → Prop
  | .inl _, k => ∀ c, c ≠ .bar → cntOf L X g k c = 0
  | .inr ⟨_, d⟩, k => TraceMma.RC p L g d.site d.v (cntOf L X g k) ∧
      (R → TraceMma.Ref p L g d (cntOf L X g k))

/-- The lane's pipeline broadcasts (and Q broadcast) deliver their operands. -/
@[expose] def RecvG (X : Execution) (g : Nat) : Prop :=
  ∀ k pc md a b c r o, X.get (g, k) = some ⟨pc, .shfl md a b c r o⟩ →
    (pc = Mma.Site.pc .bcast ∨ ∃ j, pc = Mma.Site.pc (.sh j)) → r = a

theorem led_init {g : Nat} {R : Prop} {k : Nat} (h : ∀ c, c ≠ .bar → cntOf L X g k c = 0) :
    LedInv p L X g R (.inr ⟨(), ⟨.bar1, {}⟩⟩) k :=
  have h0 : TraceMma.Ref p L g ⟨.bar1, {}⟩ (fun _ => 0) := ref_init
  ⟨by obtain ⟨r, w, hQ, -⟩ := h0; exact rc_congr ⟨r, w, hQ⟩ h, fun _ => ref_congr h0 h⟩

/-- **The ledger along the trace.** -/
theorem led (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) {R : Prop} (hR : R → RecvG X g) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) → NoUb X g k →
      LedInv p L X g R d k := by
  intro k d hk hσ
  have hw : warp L g = 12 := warp_of_mma hp hX hg hσ
  refine lift (R := roleCtl p L) (i := .mma)
    (fun d k => NoUb X g k → LedInv p L X g R d k) ?_ ?_ k d hk hσ
  · intro k s e hs he _ _ c hc
    exact cnt_entry hp hX hg (by omega) hs c
  · intro k d e d' hσ hP he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (Nat.lt_succ_self k) e he
    have hl := hP fun j hj => hno j (by omega)
    rcases d with s | ⟨u, d0⟩
    · have hc := s_cls hp hX hσ he
      have h0 : ∀ c, c ≠ .bar → cntOf L X g (k + 1) c = 0 := fun c hc' => by
        rw [cntOf_succ he c hc', SiteMachine.bump, hc c hc', hl c hc']; rfl
      change ((Mma.S p L g).next s e).map _ = _ at hn
      cases s <;> simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
      · subst hn; exact h0
      · split at hn <;> subst hn
        · exact h0
        · exact led_init h0
      · subst hn; exact led_init h0
      · cases hn
    · change (Mma.succ p L g d0 e).map _ = _ at hn
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hc hf
      have hE : TraceMma.ExpectElect L g (cntOf L X g k) e := by
        intro mk inst ld hk
        have := expect_elect hX hg he (fun mk inst ld h => ev_elect_mask hev h) mk inst ld hk
        simpa [cntOf] using this
      have hb : ∀ c, c ≠ .bar → cntOf L X g (k + 1) c =
          SiteMachine.bump (Mma.cls L g) (cntOf L X g k) e c := cntOf_succ he
      refine ⟨rc_congr (rc_step hp hl.1 hE hev hub hx) hb, fun hr => ?_⟩
      have hRA : TraceMma.RecvAt d0 e := by
        intro md a b c r o hk hs
        obtain ⟨pc, kd⟩ := e
        simp only at hk
        subst hk
        have hpc : pc = d0.site.pc := PTX.Proof.fires_event_pc hf
        refine hR hr k pc md a b c r o he ?_
        rcases hs with hs | ⟨j, hs⟩
        · exact .inl (by rw [hpc, hs])
        · exact .inr ⟨j, by rw [hpc, hs]⟩
      exact ref_congr (ref_step hp (hl.2 hr) hE hRA hev hub hx) hb


/-- The counts of the ledger are the lane's trace counts (barrier events aside). -/
theorem cntOf_eq {g k : Nat} (c : Mma.Cnt) (hc : c ≠ .bar) :
    cntOf L X g k c = ((X.tr g).take k).countP (Mma.cls L g c) := by
  simp [cntOf, hc]

/-- **The MMA ledger** (for the time table): at every pipeline state of the MMA warp reached
without undefined behaviour, the lane's counts of successful polls and commits per object, of
MMAs and of elections won and lost are the closed forms of `TraceMmaRef.RC` (place, rounds). -/
theorem ledger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {d : Mma.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hno : NoUb X g k) :
    TraceMma.RC p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) :=
  rc_congr (led hp hX hg (R := False) (fun h => h.elim) k _ hk hσ hno).1
    fun c hc => (cntOf_eq c hc).symm

/-- **The MMA ledger with its broadcast words** (`TraceMmaRef.Ref`), when the lane's
broadcasts deliver their operands. -/
theorem ledgerRef (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {d : Mma.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hno : NoUb X g k) (hR : RecvG X g) :
    TraceMma.Ref p L g d (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) :=
  ref_congr ((led hp hX hg (R := True) (fun _ => hR) k _ hk hσ hno).2 trivial)
    fun c hc => (cntOf_eq c hc).symm

/-- The ledger of the startup part of the MMA warp: no counted event yet. -/
theorem ledger_start (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {s : Mma.Start} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩)))
    (hno : NoUb X g k) (c : Mma.Cnt) (hc : c ≠ .bar) :
    ((X.tr g).take k).countP (Mma.cls L g c) = 0 := by
  rw [← cntOf_eq c hc]
  exact led hp hX hg (R := False) (fun h => h.elim) k _ hk hσ hno c hc

/-- A lane has no undefined behaviour before any of its events. -/
theorem noUb_of_get (hX : Consistent L kernel Assumptions.all m X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : NoUb X g k := by
  have hl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  intro j hj e' he'
  exact not_last hX he' (by omega)

/-- The MMA warp's polls are at its poll sites. -/
theorem ev_wait {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) {l : Loc}
    {par : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait l par ok acq sc) :
    Mma.isPoll d.site = true := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases hs : d.site <;> simp [Mma.Ev, hs, Mma.isPoll] at hev ⊢

/-- The object a poll site polls. -/
theorem poll_mb {g : Nat} (hm : Iface.IsMma L g) (r : Nat) {s : Mma.Site}
    (hs : Mma.isPoll s = true) :
    ∃ b : Iface.Mb, b.off = Mma.pollO r s ∧ b.Poller L g ∧ b.pollOffset = 0 := by
  have h1 : (2 * r + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (2 * r + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  cases s <;> simp [Mma.isPoll] at hs
  case wt k =>
    fin_cases k
    · exact ⟨.qFull 0, rfl, hm, rfl⟩
    · exact ⟨.kvFull 0, rfl, hm, rfl⟩
    · exact ⟨.qFull 1, rfl, hm, rfl⟩
    · exact ⟨.kvFull ⟨_, h1⟩, rfl, hm, rfl⟩
    · exact ⟨.pFull 0, rfl, hm, rfl⟩
    · exact ⟨.kvFull ⟨_, h2⟩, rfl, hm, rfl⟩
    · exact ⟨.pFull 1, rfl, hm, rfl⟩
    · exact ⟨.kvFull ⟨_, h1⟩, rfl, hm, rfl⟩
    · exact ⟨.pFull 0, rfl, hm, rfl⟩
    · exact ⟨.pFull 1, rfl, hm, rfl⟩
  case mw b ld =>
    fin_cases b
    · exact ⟨.p2Full 0, rfl, hm, rfl⟩
    · exact ⟨.p2Full 1, rfl, hm, rfl⟩
    · exact ⟨.p2Full 0, rfl, hm, rfl⟩
    · exact ⟨.p2Full 1, rfl, hm, rfl⟩

/-- `poll_at` of `TraceMmaRef` on the counts alone. -/
theorem poll_atC (hp : Pre p L m) {g : Nat} {d : Mma.D} {n : Mma.Cnt → Nat}
    (hJ : TraceMma.RC p L g d.site d.v n) (hs : Mma.isPoll d.site = true) :
    ∃ r, Mma.pollLoc L g d = Mma.bl L g (Mma.pollO r d.site) ∧
      Mma.pollPar L d = n (.acquire (Mma.bl L g (Mma.pollO r d.site))) % 2 := by
  obtain ⟨r, w, hQ⟩ := hJ
  obtain ⟨s, v⟩ := d
  refine ⟨r, ?_⟩
  rw [hQ.1.acq]
  cases s <;> simp [Mma.isPoll] at hs
  case wt k => exact poll_wt hp k hQ
  case mw b ld => exact poll_mw hp b ld hQ

/-- **The poll of an MMA state** (state-level `RingFacts.wait`, for `ThreadNext`): a poll the
state's site makes is of an object the MMA warp polls, with the parity of the lane's successful
polls of it. -/
theorem pollAt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {d : Mma.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hno : NoUb X g k) {e : Event} (hE : Mma.Ev p L g d e) {mm : Loc} {par : Nat}
    {ok acq : Bool} {sc : MbarScope} (hw : e.kind = .wait mm par ok acq sc) :
    ∃ b : Iface.Mb, b.Poller L g ∧ mm = b.loc L (Iface.cta L g) ∧
      par % 2 = (Iface.polls L X g k b + b.pollOffset) % 2 := by
  have hs := ev_wait hE hw
  have hm : Iface.IsMma L g := warp_of_mma hp hX hg hσ
  obtain ⟨r, hl, hpar⟩ := poll_atC hp (ledger hp hX hg hk hσ hno) hs
  obtain ⟨b, hb, hP, ho⟩ := poll_mb hm r hs
  rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hw] at h <;>
    simp only [Kind.wait.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  refine ⟨b, hP, by rw [hl, ← hb]; rfl, ?_⟩
  rw [ho, Nat.add_zero, hpar, ← hb, Nat.mod_mod, polls_cnt]


/-! ## Barrier 2, the resource operations and the allocation word along the trace -/

/-- The barrier sites of the pipeline. -/
@[expose] def barSite : Mma.Site → Bool
  | .bar1 | .bar2 _ => true
  | _ => false

/-- The resource-operation sites of the pipeline. -/
@[expose] def opSite : Mma.Site → Bool
  | .relinq _ | .dealloc _ => true
  | _ => false

/-- The barrier-2 events before a site. -/
@[expose] def barN : Mma.Site → Nat
  | .bar1 => 0
  | .dealloc _ | .exit _ => 2
  | _ => 1

/-- The resource operations before a site. -/
@[expose] def opsN : Mma.Site → Nat
  | .bar2 _ | .dealloc _ => 2
  | .exit _ => 3
  | _ => 1

theorem ev_bar {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) : Execution.isBarId 2 e = barSite d.site := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub
  cases hs : d.site <;> simp only [Mma.Ev, hs] at hev <;> mma_destruct hev <;>
    simp_all [barSite, Execution.isBarId]

theorem ev_op {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) : Tmem.Pair.isTmemOp e = opSite d.site := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub
  cases hs : d.site <;> simp only [Mma.Ev, hs] at hev <;> mma_destruct hev <;>
    simp_all [opSite, Tmem.Pair.isTmemOp]


/-- The lane's allocation (of 512 columns, to the allocation word) is before its event `k`, at
no barrier-2 event. -/
@[expose] def AllocAt (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j < k, ∃ pc, X.get (g, j) = some ⟨pc, .tc (.resource .one
    (some (Iface.wordLoc L (Iface.cta L g))) (.alloc 512))⟩ ∧ Iface.bars X g j Iface.barTmem = 0

/-- The lane read the word `ta` from the allocation word after its allocation, before its
event `k`. -/
@[expose] def ReadAt (L : Launch) (X : Execution) (g k : Nat) (ta : Value) : Prop :=
  ∃ r < k, ∃ pc ra bs, X.get (g, r) = some ⟨pc, .rd ra bs⟩ ∧
    ra.loc = Iface.wordLoc L (Iface.cta L g) ∧ ra.size = 4 ∧ rebuild 3 bs = .ok ta ∧
    AllocAt L X g r

/-- **The history invariant** of an MMA state before event `k`: its barrier-2 events and
resource operations, its allocation, the allocation word's read, and (at the first state) that
it is the role's first. -/
@[expose] def HistInv (p : Params) (L : Launch) (X : Execution) (g : Nat) :
    Mma.Start ⊕ (Σ _ : Unit, Mma.D) → Nat → Prop
  | .inl s, k => Iface.bars X g k Iface.barTmem = 0 ∧
      Tmem.Pair.tmemOps ((X.tr g).take k) = (if s = .wr then 1 else 0) ∧
      (s = .wr → AllocAt L X g k) ∧ (s = .set → ∀ j < k, InStart p L X g j)
  | .inr ⟨_, d⟩, k => Iface.bars X g k Iface.barTmem = barN d.site ∧
      Tmem.Pair.tmemOps ((X.tr g).take k) = opsN d.site ∧ AllocAt L X g k ∧
      (d.site ≠ .bar1 → d.site ≠ .ldAlloc → ReadAt L X g k d.v.ta)

theorem allocAt_mono {g j k : Nat} (h : AllocAt L X g j) (hjk : j ≤ k) : AllocAt L X g k := by
  obtain ⟨i, hi, h⟩ := h; exact ⟨i, by omega, h⟩

theorem readAt_mono {g j k : Nat} {ta : Value} (h : ReadAt L X g j ta) (hjk : j ≤ k) :
    ReadAt L X g k ta := by
  obtain ⟨i, hi, h⟩ := h; exact ⟨i, by omega, h⟩

theorem bars_succ {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (id : Nat) :
    Iface.bars X g (k + 1) id = Iface.bars X g k id + if Execution.isBarId id e then 1 else 0 :=
  countP_succ he _

theorem ops_succ {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    Tmem.Pair.tmemOps ((X.tr g).take (k + 1)) = Tmem.Pair.tmemOps ((X.tr g).take k) +
      if Tmem.Pair.isTmemOp e then 1 else 0 :=
  countP_succ he _

/-- The startup's events are no barrier-2 events and no resource operations. -/
theorem start_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g j : Nat}
    (hg : g < L.threads) (hs : InStart p L X g j) {e : Event}
    (he : X.get (g, j) = some e) :
    Execution.isBarId 2 e = false ∧ Tmem.Pair.isTmemOp e = false := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf
    exact ⟨rfl, rfl⟩
  have hk := TraceStart.start_kind hp hX hg he (fun f h => hub ⟨f, h⟩) hs
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  rcases hk with ⟨_, _, _, _, _, _, rfl⟩ | ⟨inst, ld, rfl⟩ | ⟨_, rfl, -⟩ | rfl | rfl <;>
    simp [Execution.isBarId, Tmem.Pair.isTmemOp, Iface.barStart]

theorem hist_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) :
    HistInv p L X g (.inl .set) (k + 1) := by
  have hq : ∀ j < k + 1, InStart p L X g j := fun j hj =>
    inl_le (R := roleCtl p L) hσ (Nat.le_of_lt_succ hj)
  refine ⟨?_, ?_, fun h => absurd h (by decide), fun _ => hq⟩
  · apply countP_zero
    intro j hj e he
    exact (start_quiet hp hX hg (hq j hj) he).1
  · show _ = 0
    apply countP_zero
    intro j hj e he
    exact (start_quiet hp hX hg (hq j hj) he).2


private theorem barN_gen {s : Mma.Site} (h1 : s ≠ .bar1) (h2 : ∀ l, s ≠ .dealloc l)
    (h3 : ∀ l, s ≠ .exit l) : barN s = 1 := by
  cases s <;> simp_all [barN]

private theorem opsN_gen {s : Mma.Site} (h1 : ∀ l, s ≠ .bar2 l) (h2 : ∀ l, s ≠ .dealloc l)
    (h3 : ∀ l, s ≠ .exit l) : opsN s = 1 := by
  cases s <;> simp_all [opsN]

/-- The barrier-2 events and resource operations along a step of the pipeline. -/
theorem cnt_step {s s' : Mma.Site} (hE : EndPred s s') (h1 : s = .bar1 → s' = .ldAlloc)
    (h2 : ∀ l, s = .bar2 l → s' = .dealloc l) (h3 : ∀ l, s = .dealloc l → s' = .exit l)
    (h4 : ∀ l, s = .relinq l → s' = .bar2 l) (h5 : ∀ l, s ≠ .exit l) :
    barN s + (if barSite s then 1 else 0) = barN s' ∧
      opsN s + (if opSite s then 1 else 0) = opsN s' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hE
  cases s
  case bar1 => rw [h1 rfl]; decide
  case bar2 l => rw [h2 l rfl]; simp [barN, opsN, barSite, opSite]
  case dealloc l => rw [h3 l rfl]; simp [barN, opsN, barSite, opSite]
  case relinq l => rw [h4 l rfl]; simp [barN, opsN, barSite, opSite]
  case exit l => exact absurd rfl (h5 l)
  all_goals
    refine ⟨(barN_gen e1 (fun l h => by simpa using e4 l h)
      (fun l h => by simpa using e5 l h)).symm, (opsN_gen (fun l h => by simpa using e3 l h)
      (fun l h => by simpa using e4 l h) (fun l h => by simpa using e5 l h)).symm⟩

/-- The fixed successors of the end sites. -/
theorem succ_fixed {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) :
    (d.site = .bar1 → d'.site = .ldAlloc) ∧ (∀ l, d.site = .bar2 l → d'.site = .dealloc l) ∧
      (∀ l, d.site = .dealloc l → d'.site = .exit l) ∧
      (∀ l, d.site = .relinq l → d'.site = .bar2 l) ∧ (∀ l, d.site ≠ .exit l) := by
  obtain ⟨site, v⟩ := d
  refine ⟨fun h => ?_, fun l h => ?_, fun l h => ?_, fun l h => ?_, fun l h => ?_⟩ <;>
    simp only at h <;> subst h <;> simp only [Mma.succ, Option.some.injEq, reduceCtorEq] at hn <;>
    subst hn <;> rfl

/-- **The history along the trace.** -/
theorem hist (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) → NoUb X g k →
      HistInv p L X g d k := by
  intro k d hk hσ
  refine lift (R := roleCtl p L) (i := .mma)
    (fun d k => NoUb X g k → HistInv p L X g d k) ?_ ?_ k d hk hσ
  · intro k s e hs he _ _
    exact hist_entry hp hX hg hs
  · intro k d e d' hσ hP he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (Nat.lt_succ_self k) e he
    have hl := hP fun j hj => hno j (by omega)
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
    rcases d with s | ⟨u, d0⟩
    · obtain ⟨hb, hops, hal, -⟩ := hl
      change ((Mma.S p L g).next s e).map _ = _ at hn
      have hx : s.exit = none := by
        cases s <;> first | rfl | simp [Mma.S] at hn
      have hE := TraceMma.start_event hp hat hc hf hx
      rcases hE with ⟨rfl, inst, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, bs, rfl⟩
      · simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        subst hn
        refine ⟨?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · rw [bars_succ he, hb]; rfl
        · rw [ops_succ he, hops]; rfl
      · have ha : AllocAt L X g (k + 1) := ⟨k, by omega, _, he, hb⟩
        have hb' : Iface.bars X g (k + 1) Iface.barTmem = 0 := by rw [bars_succ he, hb]; rfl
        have ho' : Tmem.Pair.tmemOps ((X.tr g).take (k + 1)) = 1 := by
          rw [ops_succ he, hops]; rfl
        simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        split at hn <;> subst hn
        · exact ⟨hb', ho', fun _ => ha, fun h => absurd h (by decide)⟩
        · exact ⟨hb', ho', ha, fun h => absurd rfl h⟩
      · simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        subst hn
        refine ⟨?_, ?_, allocAt_mono (hal rfl) (by omega), fun h => absurd rfl h⟩
        · rw [bars_succ he, hb]; rfl
        · rw [ops_succ he, hops]; rfl
    · obtain ⟨hb, hops, hal, hrd⟩ := hl
      change (Mma.succ p L g d0 e).map _ = _ at hn
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hc hf
      obtain ⟨f1, f2, f3, f4, f5⟩ := succ_fixed hx
      obtain ⟨c1, c2⟩ := cnt_step (succ_end hx) f1 f2 f3 f4 f5
      refine ⟨?_, ?_, allocAt_mono hal (by omega), fun h1 h2 => ?_⟩
      · rw [bars_succ he, hb, show Iface.barTmem = 2 from rfl, ev_bar hev hub]; exact c1
      · rw [ops_succ he, hops, ev_op hev hub]; exact c2
      by_cases hs1 : d0.site = .bar1
      · exact absurd (f1 hs1) h2
      by_cases hs2 : d0.site = .ldAlloc
      · obtain ⟨ra, bs, hk, hloc, hsz⟩ := TraceMma.ldAlloc_event hp hat hc hf hs2
        obtain ⟨site, v⟩ := d0
        simp only at hs2
        subst hs2
        obtain ⟨pc, kd⟩ := e
        simp only at hk
        subst hk
        simp only [Mma.succ] at hx
        split at hx
        · rename_i ta hr
          simp only [Option.some.injEq] at hx
          subst hx
          exact ⟨k, by omega, pc, ra, bs, he, hloc, hsz, hr, hal⟩
        · cases hx
      · rw [succ_ta hx hs2]
        exact readAt_mono (hrd hs1 hs2) (by omega)


/-! ## The commits' ranks -/

private def isCommitOne : Option Instr → Bool
  | some ⟨none, .tcCommit .one _ _ none⟩ => true
  | _ => false

private theorem cm_code_chk : ∀ c : Fin 12,
    isCommitOne kernel.code[(Mma.Site.cm c).pc]? = true := by decide +kernel

private theorem cm_code (c : Fin 12) : ∃ base off,
    kernel.code[(Mma.Site.cm c).pc]? = some ⟨none, .tcCommit .one base off none⟩ := by
  have h := cm_code_chk c
  revert h
  generalize kernel.code[(Mma.Site.cm c).pc]? = x
  intro h
  rcases x with _ | ⟨gd, op⟩
  · cases h
  · rcases gd with _ | _ <;> cases op <;> simp only [isCommitOne, Bool.false_eq_true] at h
    rename_i grp base off msk
    cases grp <;> rcases msk with _ | _ <;> simp only [Bool.false_eq_true] at h
    exact ⟨base, off, rfl⟩

private theorem commit_shape' {L : Launch} {g pc base : Nat} {off : Int} {t : TState} {e : Event}
    {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcCommit .one base off none)) e o)
    (hk : e.kind = .tc (.commit s)) :
    s.mask = BitVec.ofNat 16 (2 ^ L.rankOfCta s.mbar.cta) ∧
      s.clusterSize = L.clusterSizeOf (g / L.block) := by
  simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hg : g < L.threads
  · simp only [hg, ↓reduceIte] at hf
    cases hm : mbarClusterLoc L g t base off with
    | error f => simp only [hm, Fires] at hf; rw [hf.1] at hk; cases hk
    | ok m =>
      simp only [hm] at hf
      cases hr : TcCommit.resolve L .one (g / L.block) m
          (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta)) with
      | none =>
        simp only [hr, throw, throwThe, MonadExceptOf.throw, Fires] at hf
        rw [hf.1] at hk; cases hk
      | some s' =>
        simp only [hr, Fires] at hf
        rw [hf.1] at hk
        simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk
        subst hk
        unfold TcCommit.resolve at hr
        split_ifs at hr with hc
        simp only [Option.some.injEq] at hr
        subst hr
        exact ⟨rfl, rfl⟩
  · simp only [hg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    rw [hf.1] at hk; cases hk

/-- **A commit of the MMA warp notifies only rank 0** (its own CTA, of a one-CTA cluster). -/
theorem cm_rank (hp : Pre p L m) {g : Nat} {d : Mma.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {c : Fin 12}
    (hs : d.site = .cm c) {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp)) {r : Fin 16}
    {l : Loc} (ht : TcCommit.target sp r = some l) : r.val = 0 := by
  obtain ⟨base, off, hcode⟩ := cm_code c
  rw [hs] at hc hf
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨hmask, hsize⟩ := commit_shape' hf hk
  have hOne := hp.cluster.2.2
  have hSize := hp.cluster.1
  rw [Launch.oneDim_clusterSizeOf hOne, hSize] at hsize
  by_contra h0
  unfold TcCommit.target at ht
  rw [hsize] at ht
  simp only [Nat.lt_one_iff, h0, false_and, ↓reduceIte, reduceCtorEq] at ht


/-! ## Events at the MMA states -/

/-- The kinds of the startup part's events. -/
@[expose] def startK : Kind → Bool
  | .setMaxReg .. | .tc (.resource ..) | .wr .. => true
  | _ => false

theorem role_mma {g k : Nat} (hq : InRole p L X g k .mma) : Iface.IsMma L g := by
  obtain ⟨h, -⟩ := hq
  unfold Role.ofWarp at h
  split_ifs at h
  assumption

/-- **An event of a pipeline kind at an MMA state** is at a pipeline state, of its site's
shape. -/
theorem pipe_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hq : InRole p L X g k .mma) {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hk : startK e.kind = false) :
    ∃ d : Mma.D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      Mma.Ev p L g d e ∧ ∃ t ins o, Mma.AtD p L g d t ∧ kernel.code[d.site.pc]? = some ins ∧
        Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨-, d, hσ⟩ := hq
  rcases d with s | ⟨u, d⟩
  · exfalso
    obtain ⟨pc, kd⟩ := e
    rcases start_kind' hp hX hσ he hub with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
      simp only at h <;> subst h <;> simp [startK] at hk
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
    exact ⟨d, hσ, Mma.shape hp hat hc hf, t, ins, o, hat, hc, hf⟩

theorem ev_commit {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp)) : ∃ c, d.site = .cm c := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases hs : d.site <;> simp [Mma.Ev, hs] at hev ⊢

theorem ev_exit {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hk : e.kind = .exit) : ∃ l, d.site = .exit l := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases hs : d.site <;> simp [Mma.Ev, hs] at hev ⊢

theorem mb_off_inj {b b' : Iface.Mb} (h : b.off = b'.off) : b = b' := by
  cases b <;> cases b' <;> rename_i x y <;> simp only [Iface.Mb.off, Iface.Mb.qFull.injEq,
    Iface.Mb.qEmpty.injEq, Iface.Mb.kvFull.injEq, Iface.Mb.kvEmpty.injEq, Iface.Mb.sFull.injEq,
    Iface.Mb.pFull.injEq, Iface.Mb.p2Full.injEq, Iface.Mb.oFull.injEq, Iface.Mb.credit.injEq,
    Iface.Mb.ready.injEq, Iface.Mb.free.injEq, Iface.Mb.biasFull.injEq,
    Iface.Mb.biasEmpty.injEq, Iface.Mb.unused.injEq, reduceCtorEq] at h ⊢ <;>
    have := x.isLt <;> have := y.isLt <;> (try split_ifs at h) <;> omega

theorem mb_loc_inj {b b' : Iface.Mb} {c : Nat} (h : b.loc L c = b'.loc L c) : b = b' := by
  apply mb_off_inj
  simp only [Iface.Mb.loc, Tm.bar, Loc.mk.injEq] at h
  omega

/-- The object a commit site commits to. -/
theorem cm_mb {g : Nat} (hm : Iface.IsMma L g) (r : Nat) (c : Fin 12) :
    ∃ b : Iface.Mb, b.off = Mma.cmO r c ∧ b.Committer L g ∧ b.elected = true := by
  have h1 : (2 * r + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (2 * r + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  fin_cases c
  · exact ⟨.sFull 0, rfl, hm, rfl⟩
  · exact ⟨.sFull 1, rfl, hm, rfl⟩
  · exact ⟨.kvEmpty 0, rfl, hm, rfl⟩
  · exact ⟨.sFull 0, rfl, hm, rfl⟩
  · exact ⟨.kvEmpty ⟨_, h1⟩, rfl, hm, rfl⟩
  · exact ⟨.sFull 1, rfl, hm, rfl⟩
  · exact ⟨.kvEmpty ⟨_, h2⟩, rfl, hm, rfl⟩
  · exact ⟨.qEmpty 0, rfl, hm, rfl⟩
  · exact ⟨.qEmpty 1, rfl, hm, rfl⟩
  · exact ⟨.kvEmpty ⟨_, h1⟩, rfl, hm, rfl⟩
  · exact ⟨.oFull 0, rfl, hm, rfl⟩
  · exact ⟨.oFull 1, rfl, hm, rfl⟩

/-- `cm_at` of `TraceMmaRef` on the counts alone. -/
theorem cm_atC (hp : Pre p L m) {g : Nat} {d : Mma.D} {n : Mma.Cnt → Nat} {c : Fin 12}
    (hJ : TraceMma.RC p L g d.site d.v n) (hs : d.site = .cm c) :
    ∃ r w, TraceMma.RQ p L g d.site d.v n r w ∧ w = true ∧
      Mma.smLoc L g (Mma.cmOp L d.v c).1 (Mma.cmOp L d.v c).2 = Mma.bl L g (Mma.cmO r c) := by
  obtain ⟨r, w, hQ⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ ⊢
  subst hs
  have hc : (Mma.Site.cm c).ord ∈ Mma.cmQ := by fin_cases c <;> decide
  have hreg := cm_reg c
  exact ⟨r, w, hQ, hQ.2.1 hc, cm_loc hp c (fun h => hQ.1.regs (hreg h))⟩

/-- **A commit of the MMA warp**: at a commit site, to the object of the site in the lane's
CTA, a committed object, notifying it only. -/
theorem commit_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : InRole p L X g k .mma) {e : Event} (he : X.get (g, k) = some e)
    {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp)) :
    ∃ d : Mma.D, ∃ c, Frame.stateAt (ctl p L) X g k =
      some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧ d.site = .cm c ∧
      ∃ b : Iface.Mb, sp.mbar = b.loc L (Iface.cta L g) ∧ b.Committer L g ∧
        b.elected = true ∧ (∀ r m, TcCommit.target sp r = some m → m = sp.mbar) ∧
        (∃ r, TcCommit.target sp r = some sp.mbar) ∧
        ∀ r l, TcCommit.target sp r = some l → r.val = 0 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ, hev, t, ins, o, hat, hc, hf⟩ := pipe_at hp hX hq he hub (by rw [hk]; rfl)
  obtain ⟨c, hs⟩ := ev_commit hev hk
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨r, -, -, -, hloc⟩ := cm_atC hp (ledger hp hX hg hl hσ (noUb_of_get hX he)) hs
  obtain ⟨sp', hk', -, hmb, htg, hself⟩ := TraceMma.cm_event hp hat hc hf hub hs
  rw [hk] at hk'
  simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk'
  subst hk'
  obtain ⟨b, hb, hC, hE⟩ := cm_mb (role_mma hq) r c
  refine ⟨d, c, hσ, hs, b, ?_, hC, hE, htg, hself, fun r l h => cm_rank hp hc hf hs hk h⟩
  rw [hmb, hloc, ← hb]; rfl

/-- The elections of the MMA warp are full-mask ones. -/
theorem elect_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hq : InRole p L X g k .mma) {pc mk inst ld : Nat}
    (he : X.get (g, k) = some ⟨pc, .elect mk inst ld⟩) : mk = 4294967295 := by
  obtain ⟨d, -, hev, -⟩ := pipe_at hp hX hq he (fun f h => by cases h) rfl
  exact ev_elect_mask hev rfl

section Rows

open Iface

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

theorem row_no_init {g k : Nat} {e : Event} {ml : Loc} {c : Nat} (hq : InRole p L X g k .mma)
    (he : At X g k e) : e.kind ≠ .mbInit ml c := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_inval {g k : Nat} {e : Event} {ml : Loc} (hq : InRole p L X g k .mma)
    (he : At X g k e) : e.kind ≠ .mbInval ml := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_cp {g k : Nat} {e : Event} (c : TcCopy.Spec) (hq : InRole p L X g k .mma)
    (he : At X g k e) : e.kind ≠ .tc (.cp c) := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_shift {g k : Nat} {e : Event} (c : TcShift.Spec) (hq : InRole p L X g k .mma)
    (he : At X g k e) : e.kind ≠ .tc (.shift c) := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_clc {g k : Nat} {e : Event} {sp : Clc.Spec} {tg : List Nat}
    (hq : InRole p L X g k .mma) (he : At X g k e) : e.kind ≠ .clcIssue sp tg := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_copy {g k : Nat} {e : Event} {sp : AsyncCopy.Spec}
    (hq : InRole p L X g k .mma) (he : At X g k e) : e.kind ≠ .copy sp := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_arrive {g k : Nat} {e : Event} {ml : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hq : InRole p L X g k .mma) (he : At X g k e) :
    e.kind ≠ .arrive ml tx c rel sc := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_issue {g k : Nat} {e : Event} {a : Nat} {sp : TensorCopy.Spec}
    (hq : InRole p L X g k .mma) (he : At X g k e) : e.kind ≠ .tensorIssue a sp := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_no_arriveOn {g k : Nat} {e : Event} {ml : Loc} {noinc : Bool}
    (hq : InRole p L X g k .mma) (he : At X g k e) : e.kind ≠ .asyncArrive ml noinc := by
  intro hk; have hK := role_kind hp hX hq he; rw [hk] at hK; kind_tac

theorem row_ldst {g k : Nat} {e : Event} (hq : InRole p L X g k .mma) (he : At X g k e) :
    isLdSt e = false := by
  have hK := role_kind hp hX hq he
  obtain ⟨pc, kd⟩ := e
  unfold MmaKind CodeKind at hK
  rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp only at h <;> subst h <;> rfl

/-- The MMA warp's CTA-barrier events are `bar.sync 2, 416`. -/
theorem row_bar {g k pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (hq : InRole p L X g k .mma) (he : At X g k ⟨pc, .bar id cnt md⟩) :
    id = 2 ∧ cnt = some 416 ∧ md = .sync := by
  have hK := role_kind hp hX hq he
  unfold MmaKind CodeKind at hK
  rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp_all

omit hp hX in
/-- The named object of an MMA event is a poll's or a commit's. -/
theorem named_kind {k : Kind} (hK : MmaKind k) {ml : Loc} (hm : namedMbar k = some ml) :
    (∃ par ok acq sc, k = .wait ml par ok acq sc) ∨ ∃ sp, k = .tc (.commit sp) ∧ sp.mbar = ml := by
  unfold MmaKind CodeKind at hK
  rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> subst h <;>
    simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
  · exact .inl ⟨_, _, _, _, by rw [hm]⟩
  · exact .inr ⟨_, rfl, hm⟩

/-- **The MMA warp's rows.** -/
theorem rows (_ht : Frame.Tracked (ctl p L) X) :
    RoleRows L X (fun g k => InRole p L X g k .mma) where
  own := by
    intro g k e ml hg hq he hm
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    rcases named_kind (role_kind hp hX hq he) hm with ⟨par, ok, acq, sc, hk⟩ | ⟨sp, hk, rfl⟩
    · obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub (by rw [hk]; rfl)
      have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
      obtain ⟨b, -, hb, -⟩ := pollAt hp hX hg hl hσ (noUb_of_get hX he) hev hk
      exact ⟨b, hb⟩
    · obtain ⟨-, -, -, -, b, hb, -⟩ := commit_at hp hX hg hq he hk
      exact ⟨b, hb⟩
  wait := by
    intro g k e b par ok acq sc hg hq he hk
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
    obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub (by rw [hk]; rfl)
    have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    obtain ⟨b', hP, hb, hpar⟩ := pollAt hp hX hg hl hσ (noUb_of_get hX he) hev hk
    obtain rfl := mb_loc_inj hb
    have hacq : acq = true := by
      rcases TraceMma.ev_poll (ev_wait hev hk) hev with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
        simp only [Kind.wait.injEq, reduceCtorEq] at h
      exact h.2.2.2.1
    exact ⟨hP, hacq, hpar⟩
  arrive := by
    intro g k e b tx c rel sc hg hq he hk
    exact absurd hk (row_no_arrive hp hX hq he)
  commit := by
    intro g k e sp hg hq he hk
    obtain ⟨-, -, -, -, b, hb, hC, -, ht, -⟩ := commit_at hp hX hg hq he hk
    exact ⟨b, hb, hC, ht⟩
  issue := by
    intro g k e a sp hg hq he hk
    exact absurd hk (row_no_issue hp hX hq he)
  arriveOn := by
    intro g k e ml noinc hg hq he hk
    exact absurd hk (row_no_arriveOn hp hX hq he)
  no_init := fun _ hq he => row_no_init hp hX hq he
  no_inval := fun _ hq he => row_no_inval hp hX hq he
  elected := by
    intro g k e ml b hg hq he hm hb hel hw
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    rcases named_kind (role_kind hp hX hq he) hm with ⟨par, ok, acq, sc, hk⟩ | ⟨sp, hk, -⟩
    · exact absurd hk (hw par ok acq sc)
    obtain ⟨d, c, hσ, hs, -⟩ := commit_at hp hX hg hq he hk
    have hl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨j, rfl, d0, -, hσ0, pc, mk, inst, hj⟩ := prev_cm hl hσ hs
    have hq0 : InRole p L X g j .mma := ⟨hq.1, _, hσ0⟩
    obtain rfl := elect_at hp hX hq0 hj
    exact ⟨j, by omega, pc, inst, hj⟩
  no_cp := fun c _ hq he => row_no_cp hp hX c hq he
  no_shift := fun c _ hq he => row_no_shift hp hX c hq he
  tmem_ops := fun _ hq _ _ => role_mma hq
  bar_count := by
    intro g k e id cnt md hg hq he hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨rfl, rfl, -⟩ := row_bar hp hX hq he
    rfl
  no_bar0 := by
    intro g k e cnt md hg hq he hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨h, -⟩ := row_bar hp hX hq he
    cases h
  no_clc := fun _ hq he => row_no_clc hp hX hq he
  copy_group := by
    intro g k e sp hg hq he hk
    exact absurd hk (row_no_copy hp hX hq he)
  reg := by
    intro g k e inc n t hg hq he hk
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
    have hm := role_mma hq
    obtain ⟨-, d, hσ⟩ := hq
    have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    rcases d with s | ⟨u, d⟩
    · obtain ⟨t', ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      rcases start_kind' hp hX hσ he hub with ⟨rfl, -⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩
      · obtain ⟨-, -, -, hpre⟩ := hist hp hX hg k _ hl hσ (noUb_of_get hX he)
        change kernel.code[Mma.Start.pc .set]? = some ins at hc
        change Fires (Mma.Start.pc .set) _ _ o at hf
        obtain ⟨inst, h⟩ := TraceMma.set_event hc hf rfl
        simp only [Event.mk.injEq, Kind.setMaxReg.injEq] at h
        obtain ⟨-, rfl, rfl, -⟩ := h
        refine ⟨fun j hj ⟨_, d', h'⟩ => ?_, ?_, ?_⟩
        · obtain ⟨s', h''⟩ := hpre rfl j hj
          rw [h''] at h'
          cases h'
        · have hm' : Thread.warp L g = 12 := hm
          rw [hm']; rfl
        · have hm' : Thread.warp L g = 12 := hm
          rw [hm']; rfl
      · cases h
      · cases h
    · obtain ⟨t', ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      have hK := ev_kind (Mma.shape hp hat hc hf)
      rw [hk] at hK
      unfold CodeKind at hK
      rcases hK with h | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> cases h
  commit_self := by
    intro g k e sp hg hq he hk
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := commit_at hp hX hg hq he hk
    exact h
  bar_group := by
    intro g k pc id cnt md hg hq he
    obtain ⟨rfl, -, -⟩ := row_bar hp hX hq he
    have hm : Thread.warp L g = 12 := role_mma hq
    rw [hm]; decide
  arrive_ids := by
    intro g k pc id cnt hg hq he
    obtain ⟨-, -, h⟩ := row_bar hp hX hq he
    cases h
  bar2_last := by
    intro g i j pc cnt f hg hq he
    obtain ⟨-, -, h⟩ := row_bar hp hX hq he
    cases h
  stat_mode := by
    intro g k pc cnt md st q hg hq hst hqq he
    obtain ⟨h, -, -⟩ := row_bar hp hX hq he
    unfold statId at h
    omega
  bar_warp := by
    intro g k pc cnt md hg hq he
    have hm : Thread.warp L g = 12 := role_mma hq
    omega
  bar_sync := by
    intro g k pc cnt md hg hq he _
    exact (row_bar hp hX hq he).2.2
  bar_exit := by
    intro g k pc hg hq hw he
    obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he (fun f h => by cases h) rfl
    obtain ⟨l, hs⟩ := ev_exit hev rfl
    have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    obtain ⟨hb, -⟩ := hist hp hX hg k _ hl hσ (noUb_of_get hX he)
    rw [hb, hs]
    rfl
  ldst := by
    intro g k e hg hq he h
    rw [row_ldst hp hX hq he] at h
    cases h
  ldst_shape := by
    intro g k pc a vals sh hg hq he
    rcases he with he | he <;> have h := row_ldst hp hX hq he <;> cases h
  commit_rank := by
    intro g k e sp r l hg hq he hk ht
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := commit_at hp hX hg hq he hk
    exact h r l ht
  elect_full := by
    intro g k pc mask inst ld hg hq he
    exact elect_at hp hX hq he
  no_mma := fun _ hq _ _ => role_mma hq

end Rows

/-! ## The MMA warp's facts -/

section Facts

open Iface

/-- **The MMA operands' broadcasts** (CR-WP3-3): an MMA lane's shuffle at the Q broadcast or a
pipeline broadcast receives its own operand (lane 0's, at the same shuffle ordinal). -/
@[expose] def MmaRecv (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc md a b c r o, g < L.threads → IsMma L g →
    X.get (g, k) = some ⟨pc, .shfl md a b c r o⟩ →
    (pc = Mma.Site.pc .bcast ∨ ∃ j, pc = Mma.Site.pc (.sh j)) → r = a

theorem recvG {g : Nat} (h : MmaRecv L X) (hg : g < L.threads) (hm : IsMma L g) : RecvG X g :=
  fun k pc md a b c r o he hs => h g k pc md a b c r o hg hm he hs

/-- The kinds of the startup's events. -/
@[expose] def startupK : Kind → Bool
  | .shfl .. | .elect .. | .mbInit .. | .fenceMbarInit | .bar .. => true
  | _ => false

/-- An MMA event's kind is no startup kind and no undefined behaviour. -/
theorem mmaEv_kind {e : Event} (h : isMmaEv e = true) :
    startK e.kind = false ∧ startupK e.kind = false ∧ ∀ f, e.kind ≠ .ub f := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isMmaEv, Bool.false_eq_true] at h
  rename_i tk
  cases tk <;> simp only [Bool.false_eq_true] at h
  exact ⟨rfl, rfl, fun f h => by cases h⟩

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

theorem startupK_of {g k : Nat} (hg : g < L.threads) (hs : InStart p L X g k) {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) : startupK e.kind = true := by
  rcases TraceStart.start_kind hp hX hg he hub hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, h, -⟩ | h | h <;> rw [h] <;> rfl

/-- **An MMA lane's event of a non-startup kind is at an MMA state.** -/
theorem in_mma (ht : Frame.Tracked (ctl p L) X) {g k : Nat} (hg : g < L.threads)
    (hm : IsMma L g) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : startupK e.kind = false) : InRole p L X g k .mma := by
  rcases start_or_role hp hX ht he hub with h | h
  · rw [startupK_of hp hX hg h he hub] at hk; cases hk
  · have hw : Thread.warp L g = 12 := hm
    rw [hw] at h
    exact h

omit hp hX in
/-- At a site only the winning lane reaches, the lane has won an election (`won_pos` on the
counts). -/
theorem won_posC {g : Nat} {d : Mma.D} {n : Mma.Cnt → Nat}
    (hJ : TraceMma.RC p L g d.site d.v n)
    (hs : TraceMma.mmSite d.site = true ∨ d.site.ord ∈ Mma.cmQ) : 0 < n .won := by
  obtain ⟨r, w, hQ⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ ⊢
  have hw : w = true := by
    rcases hs with h | h
    · exact hQ.2.2.1 h
    · exact hQ.2.1 h
  have h5 : 5 < s.ord := by
    rcases hs with h | h
    · cases s with
      | qk b j => fin_cases b <;> simp [Mma.Site.ord]
      | pv b j => fin_cases b <;> simp [Mma.Site.ord] <;> split_ifs <;> omega
      | mw b ld => fin_cases b <;> simp [Mma.Site.ord]
      | _ => simp [TraceMma.mmSite] at h
    · simp [Mma.cmQ] at h; omega
  rw [hQ.1.won, hw]
  have e5 : Mma.pq 5 s.ord r = 1 := by simp only [Mma.pq]; split_ifs <;> omega
  have e6 : Mma.pq 5 s.ord r ≤ Mma.electAll s.ord r := by unfold Mma.electAll; omega
  simp only [↓reduceIte]
  omega

omit hp hX in
theorem ev_mma {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hk : isMmaEv e = true) : TraceMma.mmSite d.site = true := by
  obtain ⟨pc, kd⟩ := e
  cases hs : d.site <;> simp only [Mma.Ev, hs] at hev <;> mma_destruct hev <;>
    simp_all [TraceMma.mmSite, isMmaEv]

/-- **An MMA or a commit is made by the lane that has won an election.** -/
theorem won_before (ht : Frame.Tracked (ctl p L) X) {g k : Nat} (hg : g < L.threads)
    (hm : IsMma L g) {e : Event} (he : X.get (g, k) = some e)
    (hk : isMmaEv e = true ∨ ∃ sp, e.kind = .tc (.commit sp)) :
    ∃ j < k, ∃ pc inst, X.get (g, j) = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩ := by
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f h
    obtain ⟨pc, kd⟩ := e
    simp only at h
    subst h
    rcases hk with h | ⟨sp, h⟩ <;> cases h
  have hk' : startupK e.kind = false := by
    obtain ⟨pc, kd⟩ := e
    rcases hk with h | ⟨sp, h⟩
    · cases kd <;> simp_all [isMmaEv, startupK]
    · simp only at h; subst h; rfl
  have hq := in_mma hp hX ht hg hm he hub hk'
  have hst : startK e.kind = false := by
    obtain ⟨pc, kd⟩ := e
    rcases hk with h | ⟨sp, h⟩
    · cases kd <;> simp_all [isMmaEv, startK]
      rename_i tk; cases tk <;> simp_all
    · simp only at h; subst h; rfl
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub hst
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hJ := ledger hp hX hg hl hσ (noUb_of_get hX he)
  have hs : TraceMma.mmSite d.site = true ∨ d.site.ord ∈ Mma.cmQ := by
    rcases hk with h | ⟨sp, h⟩
    · exact .inl (ev_mma hev h)
    · obtain ⟨c, hc⟩ := ev_commit hev h
      exact .inr (by rw [hc]; fin_cases c <;> decide)
  obtain ⟨j, hj, e', hj', hc⟩ := exists_of_countP_pos (won_posC hJ hs)
  obtain ⟨pc, kd⟩ := e'
  cases kd <;> simp [Mma.cls] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨j, hj, pc, _, hj'⟩

/-- **A commit of an MMA lane**, with the counts at it: at commit site `c` with `r` rounds done,
on the lane that wins the elections, to the object at offset `cmO r c`. -/
theorem commit_full (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) {sp : TcCommit.Spec}
    (hk : e.kind = .tc (.commit sp)) :
    IsMma L g ∧ ∃ d : Mma.D, ∃ c r,
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧ d.site = .cm c ∧
      TraceMma.RQ p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) r true ∧
      sp.mbar = Mma.bl L g (Mma.cmO r c) := by
  obtain ⟨b, hb, hC, -⟩ := hring.commit hg he hk
  have hm : IsMma L g := by cases b <;> first | exact hC | exact hC.elim
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hq := in_mma hp hX ht hg hm he hub (by rw [hk]; rfl)
  obtain ⟨d, hσ, hev, t, ins, o, hat, hc, hf⟩ := pipe_at hp hX hq he hub (by rw [hk]; rfl)
  obtain ⟨c, hs⟩ := ev_commit hev hk
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨r, w, hQ, rfl, hloc⟩ := cm_atC hp (ledger hp hX hg hl hσ (noUb_of_get hX he)) hs
  obtain ⟨sp', hk', -, hmb, -⟩ := TraceMma.cm_event hp hat hc hf hub hs
  rw [hk] at hk'
  simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk'
  subst hk'
  exact ⟨hm, d, c, r, hσ, hs, hQ, hmb.trans hloc⟩

/-- **`MmaFacts.q_release`.** -/
theorem mma_q_release (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.qEmpty st).loc L (cta L g) →
      commits L X g k (.qEmpty st) < polls L X g k (.qFull st) := by
  intro g k e sp st hg he hk hmb
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := commit_full hp hX ht hring hg he hk
  have ho : Mma.cmO r c = 16 + 8 * st.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  rw [commits_cnt, polls_cnt, hQ.1.com, hQ.1.acq, hs]
  simp only [↓reduceIte, Mb.off]
  fin_cases c <;> fin_cases st <;>
    simp [Mma.cmO, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.Site.ord] at ho ⊢ <;>
    omega

/-- **`MmaFacts.kv_release`.** -/
theorem mma_kv_release (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {j : Fin 3}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.kvEmpty j).loc L (cta L g) →
      commits L X g k (.kvEmpty j) < polls L X g k (.kvFull j) := by
  intro g k e sp j hg he hk hmb
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := commit_full hp hX ht hring hg he hk
  have ho : Mma.cmO r c = 56 + 8 * j.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  have hpre : (Mma.Site.cm c).ord < 20 → r = 0 := by rw [← hs]; exact hQ.1.pre
  rw [commits_cnt, polls_cnt, hQ.1.com, hQ.1.acq, hs]
  simp only [↓reduceIte, Mb.off]
  fin_cases c <;> fin_cases j <;>
    simp [Mma.cmO, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.Site.ord, Mma.ringCount, Mma.ringRel,
      Mma.ringAcq] at ho hpre ⊢ <;>
    omega

/-- **`MmaFacts.o_commit`.** -/
theorem mma_o_commit (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
      commits L X g k (.oFull st) = 0 ∧
        ∀ i u (j : Fin 8), Tm.Pv L X g i st.val u j → i < k := by
  intro g k e sp st hg he hk hmb
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := commit_full hp hX ht hring hg he hk
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  refine ⟨?_, fun i u j hP => ?_⟩
  · rw [commits_cnt, hQ.1.com, hs]
    simp only [↓reduceIte, Mb.off]
    fin_cases c <;> fin_cases st <;>
      simp [Mma.cmO, Mma.commitAt, Mma.pq, Mma.Site.ord] at ho ⊢
  · by_contra hik
    have h0 := hP.oc
    have hki : k + 1 ≤ i := by
      rcases Nat.lt_or_ge k i with h | h
      · omega
      · obtain rfl : i = k := by omega
        obtain ⟨pc, da, hi⟩ := hP.issue
        have he' : X.get (g, i) = some e := he
        rw [hi] at he'
        obtain rfl := Option.some.inj he'
        cases hk
    have h1 := countP_mono (X := X) (g := g) (commitsTo (Tm.oFull L (g / L.block) st.val)) hki
    rw [countP_succ he] at h1
    have : commitsTo (Tm.oFull L (g / L.block) st.val) e = true := by
      obtain ⟨pc, kd⟩ := e
      simp only at hk; subst hk
      simp only [commitsTo, decide_eq_true_eq]
      exact hmb
    simp only [this, ↓reduceIte] at h1
    omega

/-- **A resource operation of an MMA lane**, in group one and of the shape of its count: the
allocation at the startup part's allocation state, the relinquishment, or a deallocation after
the second barrier-2 event of the column read from the allocation word. -/
theorem res_at (ht : Frame.Tracked (ctl p L) X) {g k pc : Nat} (hg : g < L.threads)
    (hm : IsMma L g) {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    grp = .one ∧ Tmem.Pair.TmemShape (Tmem.Pair.tmemOps ((X.tr g).take k)) act ∧
      ((act = .alloc 512 ∧ dst = some (wordLoc L (cta L g)) ∧
        bars X g k barTmem = 0 ∧ pc = Mma.Start.pc .alloc ∧
        Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .alloc⟩))) ∨
      act = .relinquish ∨
      ∃ a ta, act = .dealloc a 512 ∧ 2 ≤ bars X g k barTmem ∧ ReadAt L X g k ta ∧
        ∀ col, ta = .bits 32 (BitVec.ofNat 64 col) → a = col % 2 ^ 32) := by
  have hub : ∀ f, Kind.tc (.resource grp dst act) ≠ .ub f := fun f h => by cases h
  have hq := in_mma hp hX ht hg hm he hub rfl
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, d, hσ⟩ := hq
  have hH := hist hp hX hg k d hl hσ (noUb_of_get hX he)
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  rcases d with s | ⟨u, d⟩
  · have hx : s.exit = none := by
      cases s <;> first | rfl | exact absurd hσ (fun h => not_enter hl h)
    obtain ⟨hb, hops, -, -⟩ := hH
    change kernel.code[Mma.Start.pc s]? = some ins at hc
    change Fires (Mma.Start.pc s) _ _ o at hf
    rcases TraceMma.start_event hp hat hc hf hx with ⟨rfl, inst, h⟩ | ⟨rfl, h⟩ | ⟨rfl, bs, h⟩ <;>
      simp only [Event.mk.injEq, reduceCtorEq, and_false] at h
    simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
    obtain ⟨rfl, ⟨rfl, rfl, rfl⟩⟩ := h
    simp only [reduceCtorEq, ↓reduceIte] at hops
    refine ⟨rfl, by rw [hops]; rfl, .inl ⟨rfl, rfl, hb, rfl, hσ⟩⟩
  · obtain ⟨hb, hops, -, hrd⟩ := hH
    have hev : Mma.Ev p L g d _ := Mma.shape hp hat hc hf
    have hop := ev_op hev hub
    simp only [Tmem.Pair.isTmemOp] at hop
    obtain ⟨site, v⟩ := d
    cases site <;> simp only [opSite, Bool.true_eq_false] at hop
    case relinq l =>
      have h := TraceMma.relinq_event (d := ⟨.relinq l, v⟩) (t := t) hp hc hf rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨rfl, by rw [hops]; rfl, .inr (.inl rfl)⟩
    case dealloc l =>
      obtain ⟨a, h, ha⟩ := TraceMma.dealloc_event hp hat hc hf hub rfl
      simp only [Kind.tc.injEq, TcKind.resource.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨rfl, by rw [hops]; exact ⟨a, rfl⟩, .inr (.inr ⟨a, v.ta, rfl, ?_,
        hrd (by simp) (by simp), ha⟩)⟩
      rw [hb]; exact Nat.le_refl _

omit hp hX in
/-- **`MmaFacts.tmem_ops`.** -/
theorem mma_tmem_ops (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
      e.kind = .tc (.resource grp dst r) → IsMma L g := by
  intro g k e grp dst r hg he hk
  by_contra hm
  exact htm hg hm he hk

/-- **`MmaFacts.tmem1`.** -/
theorem mma_tmem1 (ht : Frame.Tracked (ctl p L) X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    Tmem.One.Tmem1Ops L X 12 := by
  refine ⟨by rw [hp.block]; decide, fun {g k pc grp dst act} hg he => ?_⟩
  have hm := mma_tmem_ops htm hg he rfl
  obtain ⟨h1, h2, -⟩ := res_at hp hX ht hg hm he
  exact ⟨hm, h1, h2⟩

/-- **`MmaFacts.tmem_exit`.** -/
theorem mma_tmem_exit (ht : Frame.Tracked (ctl p L) X) :
    ∀ {g k pc}, g < L.threads → IsMma L g → At X g k ⟨pc, .exit⟩ →
      Tmem.Pair.tmemOps (pre X g k) = 3 := by
  intro g k pc hg hm he
  have hq := in_mma hp hX ht hg hm he (fun f h => by cases h) rfl
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he (fun f h => by cases h) rfl
  obtain ⟨l, hs⟩ := ev_exit hev rfl
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, hops, -⟩ := hist hp hX hg k _ hl hσ (noUb_of_get hX he)
  change Tmem.Pair.tmemOps ((X.tr g).take k) = 3
  rw [hops, hs]; rfl

/-- At exit the MMA lane has passed a P-full poll for each S-full commit of that stage. -/
theorem s_commits_le_polls_on_exit (ht : Frame.Tracked (ctl p L) X) {g k pc : Nat}
    (hg : g < L.threads) (hm : IsMma L g) (he : At X g k ⟨pc, .exit⟩) (st : Fin 2) :
    commits L X g k (.sFull st) ≤ polls L X g k (.pFull st) := by
  have hq := in_mma hp hX ht hg hm he (fun _ h => by cases h) rfl
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he (fun _ h => by cases h) rfl
  obtain ⟨late, hs⟩ := ev_exit hev rfl
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨r, w, hJ⟩ := ledger hp hX hg hl hσ (noUb_of_get hX he)
  rw [commits_cnt, polls_cnt, hJ.1.com, hJ.1.acq, hs]
  fin_cases st <;> cases late <;> cases w <;>
    simp [Mb.off, Mma.Site.ord, Mma.commitAt, Mma.acqAt, Mma.pq, Nat.add_comm]

/-- An O-full commit follows the first MMA of the tile. -/
theorem mma_before_o_commit (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    {g k pc : Nat} {sp : TcCommit.Spec} {st : Fin 2} (hg : g < L.threads)
    (he : At X g k ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = (Mb.oFull st).loc L (cta L g)) :
    ∃ i < k, ∃ e, At X g i e ∧ isMmaEv e = true := by
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := commit_full hp hX ht hring hg he rfl
  rw [hloc, loc_bl] at hm
  have ho := TraceMma.bl_inj.mp hm
  have hN := hQ.2.2.2
  simp only [↓reduceIte, hs, cls_mma] at hN
  have hpos : 1 ≤ ((X.tr g).take k).countP isMmaEv := by
    rw [hN]
    fin_cases c <;> fin_cases st <;>
      simp [Mma.cmO, Mb.off, mmaAt, mmPl, jOff, Mma.Site.ord, Mma.pq] at ho ⊢ <;> omega
  obtain ⟨i, e, hi, hie, hme, -⟩ := V5.Core.exists_nthEv (n := 0) hpos
  exact ⟨i, hi, e, hie, hme⟩

/-- **`MmaFacts.alloc_dst`.** -/
theorem mma_alloc_dst (ht : Frame.Tracked (ctl p L) X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    ∀ {g k pc grp dst n}, g < L.threads →
      At X g k ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → dst = some (wordLoc L (cta L g)) := by
  intro g k pc grp dst n hg he
  have hm := mma_tmem_ops htm hg he rfl
  obtain ⟨-, -, ⟨-, h, -⟩ | h | ⟨a, ta, h, -⟩⟩ := res_at hp hX ht hg hm he
  · exact h
  · cases h
  · cases h

/-- **`MmaFacts.dealloc_word`.** -/
theorem mma_dealloc_word (ht : Frame.Tracked (ctl p L) X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    ∀ {g k pc grp dst a n}, g < L.threads →
      At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
      ∃ j r pcj pcr grp' nn ra bs, j < r ∧ r < k ∧
        At X g j ⟨pcj, .tc (.resource grp' (some (wordLoc L (cta L g))) (.alloc nn))⟩ ∧
        At X g r ⟨pcr, .rd ra bs⟩ ∧ ra.loc = wordLoc L (cta L g) ∧ ra.size = 4 ∧
        ∀ col, bs = (colBytes col).map some → a = col % 2 ^ 32 := by
  intro g k pc grp dst a n hg he
  have hm := mma_tmem_ops htm hg he rfl
  obtain ⟨-, -, ⟨h, -⟩ | h | ⟨a', ta, h, -, hrd, ha⟩⟩ := res_at hp hX ht hg hm he
  · cases h
  · cases h
  simp only [Tmem.Request.dealloc.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨r, hr, pcr, ra, bs, hre, hloc, hsz, hrb, j, hj, pcj, hje, -⟩ := hrd
  refine ⟨j, r, pcj, pcr, .one, 512, ra, bs, hj, hr, hje, hre, hloc, hsz, fun col hcol => ?_⟩
  subst hcol
  rw [TraceMma.rebuild_colBytes] at hrb
  exact ha col (Except.ok.inj hrb).symm

/-- **`MmaFacts.dealloc_bar`.** -/
theorem mma_dealloc_bar (ht : Frame.Tracked (ctl p L) X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    ∀ {g k pc grp dst a n}, g < L.threads →
      At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ → 2 ≤ bars X g k barTmem := by
  intro g k pc grp dst a n hg he
  have hm := mma_tmem_ops htm hg he rfl
  obtain ⟨-, -, ⟨h, -⟩ | h | ⟨a', ta, h, hb, -⟩⟩ := res_at hp hX ht hg hm he
  · cases h
  · cases h
  · exact hb

/-- **`MmaFacts.alloc_bar`.** -/
theorem mma_alloc_bar (ht : Frame.Tracked (ctl p L) X) :
    ∀ {g i pc cnt md}, g < L.threads → IsMma L g →
      At X g i ⟨pc, .bar barTmem cnt md⟩ →
      ∃ j < i, ∃ pc' grp dst n, At X g j ⟨pc', .tc (.resource grp dst (.alloc n))⟩ ∧
        bars X g j barTmem = 0 := by
  intro g i pc cnt md hg hm he
  have hub : ∀ f, Kind.bar barTmem cnt md ≠ .ub f := fun f h => by cases h
  rcases start_or_role hp hX ht he hub with h | h
  · rcases TraceStart.start_kind hp hX hg he hub h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h, -⟩ | h | h <;> simp [barTmem, barStart] at h
  have hw : Thread.warp L g = 12 := hm
  rw [hw] at h
  obtain ⟨d, hσ, -⟩ := pipe_at hp hX h he hub rfl
  have hl : i ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, ⟨j, hj, pc', hje, hb⟩, -⟩ := hist hp hX hg i _ hl hσ (noUb_of_get hX he)
  exact ⟨j, hj, pc', _, _, _, hje, hb⟩

/-- **`MmaFacts.alloc_store`**, on an execution without undefined behaviour. -/
theorem mma_alloc_store (ht : Frame.Tracked (ctl p L) X) (hnu : ¬ HasUb X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads →
      ¬ IsMma L g → At X g k e → e.kind ≠ .tc (.resource grp dst r)) :
    ∀ {g j pc grp dst n}, g < L.threads → lane L g = 0 →
      At X g j ⟨pc, .tc (.resource grp (some dst) (.alloc n))⟩ → j + 1 < (X.tr g).length →
      ∃ bs, At X g (j + 1) ⟨pc, .wr { loc := dst, size := 4 } bs⟩ := by
  intro g j pc grp dst n hg hl0 he hlen
  have hm := mma_tmem_ops htm hg he rfl
  obtain ⟨-, -, ⟨-, hd, -, rfl, hσ⟩ | h | ⟨a', ta, h, -⟩⟩ := res_at hp hX ht hg hm he
  · obtain rfl := Option.some.inj hd
    obtain ⟨e', he'⟩ := get_of_lt (X := X) hlen
    have hl' : laneOf L g = 0 := hl0
    have hσ' : Frame.stateAt (ctl p L) X g (j + 1) = some (some (.inr ⟨.mma, .inl .wr⟩)) := by
      rw [step_role (R := roleCtl p L) hσ he]
      simp [roleCtl, Mma.S, hl', SiteMachine.enter, Mma.Start.exit]
    have hub : ∀ f, e'.kind ≠ .ub f := fun f h => hnu ⟨(g, j + 1), e'.pc, f, by
      rw [he']; obtain ⟨pc', kd⟩ := e'; simp only at h; subst h; rfl⟩
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he' hub hσ'
    obtain ⟨bs, h⟩ := TraceMma.wr_event hp hat hc hf rfl
    subst h
    exact ⟨bs, he'⟩
  · cases h
  · cases h

/-- An ordinary read of the MMA warp follows its lane's allocation. -/
theorem alloc_before_read (ht : Frame.Tracked (ctl p L) X)
    {g k pc : Nat} {a : Acc} {bs : List (Option Byte)} (hg : g < L.threads) (hm : IsMma L g)
    (he : At X g k ⟨pc, .rd a bs⟩) : AllocAt L X g k := by
  have hub : ∀ f, (Kind.rd a bs) ≠ .ub f := by intro f h; cases h
  obtain ⟨-, d, hσ⟩ := in_mma hp hX ht hg hm he hub rfl
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  rcases d with s | ⟨_, d⟩
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
    have hs : s.exit = none := by
      cases s <;> first | rfl | exact absurd hσ (fun h => not_enter hk h)
    rcases start_event hp hat hc hf hs with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨rfl, _, h⟩ <;> cases h
  · exact (hist hp hX hg k _ hk hσ (noUb_of_get hX he)).2.2.1

/-- An ordinary write of the MMA warp is lane zero's allocation result. -/
theorem alloc_writer (ht : Frame.Tracked (ctl p L) X)
    {g k pc : Nat} {a : Acc} {bs : List Byte} (hg : g < L.threads) (hm : IsMma L g)
    (he : At X g k ⟨pc, .wr a bs⟩) :
    ∃ j, k = j + 1 ∧ lane L g = 0 ∧
      At X g j ⟨pc, .tc (.resource .one (some a.loc) (.alloc 512))⟩ := by
  have hub : ∀ f, (Kind.wr a bs) ≠ .ub f := by intro f h; cases h
  obtain ⟨-, d, hσ⟩ := in_mma hp hX ht hg hm he hub rfl
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hd : d = .inl .wr := by
    rcases d with s | ⟨_, d⟩
    · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      have hs : s.exit = none := by
        cases s <;> first | rfl | exact absurd hσ (fun h => not_enter hk h)
      rcases start_event hp hat hc hf hs with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨rfl, _, _⟩
      · cases h
      · cases h
      · rfl
    · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      have hw := ev_kind (Mma.shape hp hat hc hf)
      simp [CodeKind] at hw
  subst d
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  obtain ⟨_, hw⟩ := wr_event hp hat hc hf rfl
  simp only [Event.mk.injEq, Kind.wr.injEq] at hw
  obtain ⟨rfl, rfl, -⟩ := hw
  let P : (roleCtl p L g .mma).D → Nat → Prop := fun d n =>
    d = .inl .wr → NoUb X g n →
      ∃ j, n = j + 1 ∧ lane L g = 0 ∧
        At X g j ⟨Mma.Start.pc .wr, .tc (.resource .one (some (wordLoc L (cta L g)))
          (.alloc 512))⟩
  refine lift (R := roleCtl p L) (i := .mma) P ?_ ?_ k _ hk hσ rfl (noUb_of_get hX he)
  · intro j s e hs he hin h
    cases h
  · intro j d e d' hstate _ hj hn hd hno
    subst d'
    rcases d with s | ⟨_, d⟩
    · change ((Mma.S p L g).next s e).map _ = _ at hn
      cases s <;> simp [Mma.S, SiteMachine.enter, Mma.Start.exit] at hn
      next =>
        have hzero : laneOf L g = 0 := by
          by_contra h
          simp [h] at hn
        have hu := hno j (Nat.lt_succ_self j) e hj
        obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX hj hu hstate
        exact ⟨j, rfl, hzero, (alloc_event hp hat hc hf rfl) ▸ hj⟩
    · change (Mma.succ p L g d e).map _ = _ at hn
      cases h : Mma.succ p L g d e <;> simp [h] at hn

omit hp hX in
/-- **`MmaFacts.mma_role`.** -/
theorem mma_mma_role (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e →
      isMmaEv e = false) :
    ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g := by
  intro g k e hg he hk
  by_contra hm
  rw [hmr hg hm he] at hk
  cases hk

/-- **`MmaFacts.mma_bar`.** -/
theorem mma_mma_bar (ht : Frame.Tracked (ctl p L) X)
    (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false) :
    ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → 1 ≤ bars X g k barTmem := by
  intro g k e hg he hk
  have hm := mma_mma_role hmr hg he hk
  obtain ⟨hst, hk', hub⟩ := mmaEv_kind hk
  have hq := in_mma hp hX ht hg hm he hub hk'
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub hst
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨hb, -⟩ := hist hp hX hg k _ hl hσ (noUb_of_get hX he)
  have hs := ev_mma hev hk
  rw [hb]
  obtain ⟨site, v⟩ := d
  cases site <;> simp [TraceMma.mmSite, barN] at hs ⊢

omit hp in
/-- Two MMA lanes of a CTA that have each won an election are the same lane. -/
theorem same_lane {g h i j : Nat} (hg : g < L.threads) (hh : h < L.threads) (hmg : IsMma L g)
    (hmh : IsMma L h) (hc : cta L g = cta L h) {pc pc' inst inst' : Nat}
    (hi : X.get (g, i) = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩)
    (hj : X.get (h, j) = some ⟨pc', .elect 4294967295 inst' (laneOf L h)⟩) : g = h := by
  have hw : SameWarp L g h := ⟨⟨hg, hh, hc⟩, by
    have h1 : Iface.warp L g = 12 := hmg
    have h2 : Iface.warp L h = 12 := hmh
    unfold Iface.warp at h1 h2; omega⟩
  exact won_same hX hw hi hj

/-- **`MmaFacts.one_lane`.** -/
theorem mma_one_lane (ht : Frame.Tracked (ctl p L) X) :
    ∀ {g h i j e f}, g < L.threads → h < L.threads → IsMma L g → IsMma L h →
      cta L g = cta L h → At X g i e → At X h j f → isMmaEv e = true → isMmaEv f = true →
      g = h := by
  intro g h i j e f hg hh hmg hmh hc he hf hke hkf
  obtain ⟨i', -, pc, inst, hi⟩ := won_before hp hX ht hg hmg he (.inl hke)
  obtain ⟨j', -, pc', inst', hj⟩ := won_before hp hX ht hh hmh hf (.inl hkf)
  exact same_lane hX hg hh hmg hmh hc hi hj

/-- **`MmaFacts.tc_one`.** -/
theorem mma_tc_one (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false) :
    ∀ {i i' : EvId}, Tmem.Access.IsMma X i →
      (Tmem.Access.IsMma X i' ∨ ∃ s, X.Commit i' s) →
      i.1 / L.block = i'.1 / L.block → i.1 = i'.1 := by
  intro ⟨g, k⟩ ⟨h, k'⟩ hi hi' hc
  obtain ⟨d, s, acc, mask, pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  have hke : isMmaEv ⟨pc, .tc (.mma d s acc mask)⟩ = true := rfl
  have hmg := mma_mma_role hmr hg he hke
  obtain ⟨i1, -, pc1, inst1, h1⟩ := won_before hp hX ht hg hmg he (.inl hke)
  rcases hi' with ⟨d', s', acc', mask', pc', hf⟩ | ⟨sp, pc', hf⟩
  · have hh := Frame.lt_of_get hX hf
    have hkf : isMmaEv ⟨pc', .tc (.mma d' s' acc' mask')⟩ = true := rfl
    have hmh := mma_mma_role hmr hh hf hkf
    obtain ⟨j1, -, pc2, inst2, h2⟩ := won_before hp hX ht hh hmh hf (.inl hkf)
    exact same_lane hX hg hh hmg hmh hc h1 h2
  · have hh := Frame.lt_of_get hX hf
    obtain ⟨hmh, -⟩ := commit_full hp hX ht hring hh hf rfl
    obtain ⟨j1, -, pc2, inst2, h2⟩ := won_before hp hX ht hh hmh hf (.inr ⟨sp, rfl⟩)
    exact same_lane hX hg hh hmg hmh hc h1 h2

/-- **An MMA lane's elections are those it won and those it lost.** -/
theorem elections_eq (ht : Frame.Tracked (ctl p L) X) {g : Nat} (hg : g < L.threads)
    (hm : IsMma L g) (k : Nat) :
    elections X g k = ((X.tr g).take k).countP (Mma.cls L g .won) +
      ((X.tr g).take k).countP (Mma.cls L g .lost) := by
  induction k with
  | zero => simp [elections]
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ := get_of_lt (X := X) hk
      simp only [elections] at ih ⊢
      rw [countP_succ he, countP_succ he, countP_succ he, ih]
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [isElectEv, Mma.cls]
      rename_i mk inst ld
      have hub : ∀ f, Kind.elect mk inst ld ≠ .ub f := fun f h => by cases h
      rcases start_or_role hp hX ht he hub with h | h
      · obtain ⟨s, hσ⟩ := h
        have h0 := start_elect_warp0 hp hX hg hσ he rfl
        have h12 : Iface.warp L g = 12 := hm
        exact absurd (h12.symm.trans h0) (by decide)
      have hw : Thread.warp L g = 12 := hm
      rw [hw] at h
      obtain rfl := elect_at hp hX h he
      by_cases hl : ld = laneOf L g <;> simp [hl] <;> omega
    · simp only [elections, List.take_of_length_le (show (X.tr g).length ≤ k + 1 by omega),
        List.take_of_length_le (show (X.tr g).length ≤ k by omega)] at ih ⊢
      exact ih

omit hp hX in
theorem rc_sum (n : Nat) : Mma.ringCount n 0 + Mma.ringCount n 1 + Mma.ringCount n 2 = n := by
  simp only [Mma.ringCount]
  have := Nat.mod_lt n (show 3 > 0 by decide)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> omega

omit hp hX in
theorem acq_sum (q r : Nat) :
    Mma.acqAt q r 32 + Mma.acqAt q r 40 + Mma.acqAt q r 48 = Mma.ringAcq q r := by
  have h0 := acq_ring (q := q) (r := r) (x := 0) (by decide)
  have h1 := acq_ring (q := q) (r := r) (x := 1) (by decide)
  have h2 := acq_ring (q := q) (r := r) (x := 2) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1 h2
  rw [h0, h1, h2]; exact rc_sum _

omit hp hX in
theorem com_sum (q r : Nat) :
    Mma.commitAt q r 56 + Mma.commitAt q r 64 + Mma.commitAt q r 72 = Mma.ringRel q r := by
  simp only [Mma.commitAt]
  norm_num
  exact rc_sum _

omit hp hX in
/-- The closed-form counts at a QK MMA. -/
theorem qk_counts (b : Fin 4) (j : Fin 8) (r : Nat) (hpre : (Mma.Site.qk b j).ord < 20 → r = 0) :
    let q := (Mma.Site.qk b j).ord
    let st := b.val % 2
    let u := if b.val < 2 then 0 else r + 1
    Mma.commitAt q r (80 + 8 * st) = u ∧ Mma.acqAt q r (96 + 8 * st) = u ∧
      Mma.acqAt q r (112 + 8 * st) = u ∧
      Mma.acqAt q r 32 + Mma.acqAt q r 40 + Mma.acqAt q r 48 = 2 * u + 1 ∧
      Mma.commitAt q r 56 + Mma.commitAt q r 64 + Mma.commitAt q r 72 ≤ 2 * u ∧
      Mma.acqAt q r (8 * st) = 1 ∧ Mma.commitAt q r (16 + 8 * st) = 0 ∧
      Mma.electAll q r + 1 = 8 * u + (if st = 0 then (if u = 0 then 2 else 0) else 4) := by
  intro q st u
  rw [acq_sum, com_sum]
  fin_cases b <;>
    simp [q, st, u, Mma.Site.ord, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.electAll,
      Mma.ringAcq, Mma.ringRel] at hpre ⊢ <;> omega

omit hp hX in
/-- The closed-form counts at a PV MMA. -/
theorem pv_counts (b : Fin 4) (j : Fin 8) (r : Nat) :
    let q := (Mma.Site.pv b j).ord
    let st := b.val % 2
    Mma.commitAt q r (80 + 8 * st) = r + 1 ∧ Mma.acqAt q r (96 + 8 * st) = r + 1 ∧
      Mma.acqAt q r (112 + 8 * st) = r + (if 5 < j.val then 1 else 0) ∧
      2 * r + 2 ≤ Mma.acqAt q r 32 + Mma.acqAt q r 40 + Mma.acqAt q r 48 ∧
      Mma.acqAt q r 32 + Mma.acqAt q r 40 + Mma.acqAt q r 48 ≤ 2 * r + 2 + st ∧
      Mma.commitAt q r 56 + Mma.commitAt q r 64 + Mma.commitAt q r 72 ≤ 2 * r + 1 ∧
      Mma.commitAt q r (144 + 8 * st) = 0 ∧ (st = 1 → Mma.electAll q r = 8 * r + 9) := by
  intro q st
  rw [acq_sum, com_sum]
  fin_cases b <;> by_cases hj : 5 < j.val <;>
    simp [q, st, Mma.Site.ord, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.electAll,
      Mma.ringAcq, Mma.ringRel, hj] <;> omega

/-- **The QK MMA at a QK state** (`Tm.Qk`), with the counts of the state. -/
theorem qk_at (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) {g k : Nat}
    (hg : g < L.threads) (hm : IsMma L g) {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {b : Fin 4}
    {j : Fin 8} (hs : d.site = .qk b j) :
    ∃ r, TraceMma.RQ p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) r
      true ∧ Tm.Qk L X g k (b.val % 2) (if b.val < 2 then 0 else r + 1) j := by
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hJ := ledgerRef hp hX hg hl hσ (noUb_of_get hX he) (recvG hrecv hg hm)
  obtain ⟨r, w, hQ, hacc, hst, hqd⟩ := TraceMma.qk_words hp hJ hs
  obtain rfl : w = true := hQ.2.2.1 (by rw [hs]; rfl)
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  obtain ⟨pc, rfl⟩ := TraceMma.qk_event hp hg hat hc hf hs (Nat.mod_lt _ (by decide)) hacc hst
    hqd
  have hpre : (Mma.Site.qk b j).ord < 20 → r = 0 := by rw [← hs]; exact hQ.1.pre
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := qk_counts b j r hpre
  have hn := hQ.1
  rw [hs] at hn
  refine ⟨r, hQ, ⟨⟨pc, _, _, he⟩, fun {d' s' acc mask} hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨pc', hi⟩ := hi
    rw [he] at hi
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi
    obtain ⟨-, -, rfl, -⟩ := hi
    exact ⟨rfl, rfl⟩
  · have h := hn.com (80 + 8 * (b.val % 2))
    simp only [↓reduceIte, cls_commit] at h
    exact h.trans c1
  · have h := hn.acq (96 + 8 * (b.val % 2))
    simp only [cls_acquire] at h
    exact h.trans c2
  · have h := hn.acq (112 + 8 * (b.val % 2))
    simp only [cls_acquire] at h
    exact h.trans c3
  · have h0 := hn.acq 32
    have h1 := hn.acq 40
    have h2 := hn.acq 48
    simp only [cls_acquire] at h0 h1 h2
    unfold Tm.kvPolls okPolls
    rw [← c4]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2
  · have h0 := hn.com 56
    have h1 := hn.com 64
    have h2 := hn.com 72
    simp only [↓reduceIte, cls_commit] at h0 h1 h2
    unfold Tm.kvRels
    rw [h0, h1, h2]
    exact c5
  · have h := hn.acq (8 * (b.val % 2))
    simp only [cls_acquire] at h
    exact h.trans c6
  · have h := hn.com (16 + 8 * (b.val % 2))
    simp only [↓reduceIte, cls_commit] at h
    exact h.trans c7
  · rw [elections_eq hp hX ht hg hm, hn.won, hn.lost]
    simpa using c8

omit hp hX in
theorem accum_flag (j : Fin 8) (r : Nat) :
    (if j.val = 0 then scmpi .ne .b (Mma.iw (if r = 0 then 0 else 1)) 0 else true) =
      (j.val != 0 || r != 0) := by
  by_cases hj : j.val = 0
  · have e1 : (j.val != 0) = false := by rw [hj]; rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj), e1, Bool.false_or]
    by_cases hr : r = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), hr]; decide
    · have e2 : (r != 0) = true := bne_iff_ne.mpr hr
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr), e2]; decide
  · have e1 : (j.val != 0) = true := bne_iff_ne.mpr hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj), e1, Bool.true_or]

/-- **The PV MMA at a PV state** (`Tm.Pv`), with the counts of the state. -/
theorem pv_at (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) {g k : Nat}
    (hg : g < L.threads) (hm : IsMma L g) {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {b : Fin 4}
    {j : Fin 8} (hs : d.site = .pv b j) :
    ∃ r, TraceMma.RQ p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) r
      true ∧ Tm.Pv L X g k (b.val % 2) r j := by
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hJ := ledgerRef hp hX hg hl hσ (noUb_of_get hX he) (recvG hrecv hg hm)
  obtain ⟨r, w, hQ, hacc, ha, hb, hac⟩ := TraceMma.pv_words hJ (.inr (.inl ⟨j, hs⟩))
  obtain rfl : w = true := hQ.2.2.1 (by rw [hs]; rfl)
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  obtain ⟨pc, rfl⟩ := TraceMma.pv_event hp hg hat hc hf hs (Nat.mod_lt _ (by decide)) hacc ha hb
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := pv_counts b j r
  have hn := hQ.1
  rw [hs] at hn
  rw [hac, accum_flag] at he
  refine ⟨r, hQ, ⟨⟨pc, _, he⟩, fun {d' s' acc mask} hi => ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_,
    fun h1 => ?_⟩⟩
  · obtain ⟨pc', hi⟩ := hi
    rw [he] at hi
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi
    obtain ⟨-, -, rfl, -⟩ := hi
    rfl
  · have h := hn.com (80 + 8 * (b.val % 2))
    simp only [↓reduceIte, cls_commit] at h
    exact h.trans c1
  · have h := hn.acq (96 + 8 * (b.val % 2))
    simp only [cls_acquire] at h
    exact h.trans c2
  · have h := hn.acq (112 + 8 * (b.val % 2))
    simp only [cls_acquire] at h
    exact h.trans c3
  all_goals try
    (have h0 := hn.acq 32
     have h1 := hn.acq 40
     have h2 := hn.acq 48
     simp only [cls_acquire] at h0 h1 h2
     unfold Tm.kvPolls okPolls
     rw [h0, h1, h2]
     first | exact c4 | exact c5)
  · have h0 := hn.com 56
    have h1 := hn.com 64
    have h2 := hn.com 72
    simp only [↓reduceIte, cls_commit] at h0 h1 h2
    unfold Tm.kvRels
    rw [h0, h1, h2]
    exact c6
  · have h := hn.com (144 + 8 * (b.val % 2))
    simp only [↓reduceIte, cls_commit] at h
    exact h.trans c7
  · rw [elections_eq hp hX ht hg hm, hn.won, hn.lost]
    simpa using c8 h1

omit hp hX in
theorem ev_mma_site {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hk : isMmaEv e = true) :
    (∃ b j, d.site = .qk b j) ∨ ∃ b j, d.site = .pv b j := by
  obtain ⟨pc, kd⟩ := e
  have hs := ev_mma hev hk
  obtain ⟨site, v⟩ := d
  cases site <;> simp only [TraceMma.mmSite, Bool.false_eq_true] at hs
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · simp only [Mma.Ev] at hev
    rcases hev with ⟨ok, h⟩ | ⟨f, h⟩ <;> subst h <;> cases hk

/-- **`MmaFacts.mma`.** -/
theorem mma_mma (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) :
    ∀ {g k e}, g < L.threads → IsMma L g → At X g k e → isMmaEv e = true →
      ∃ st < 2, ∃ u, ∃ j : Fin 8, Tm.Qk L X g k st u j ∨ Tm.Pv L X g k st u j := by
  intro g k e hg hm he hk
  obtain ⟨hst, hk', hub⟩ := mmaEv_kind hk
  have hq := in_mma hp hX ht hg hm he hub hk'
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub hst
  rcases ev_mma_site hev hk with ⟨b, j, hs⟩ | ⟨b, j, hs⟩
  · obtain ⟨r, -, h⟩ := qk_at hp hX ht hrecv hg hm hσ he hub hs
    exact ⟨_, Nat.mod_lt _ (by decide), _, j, .inl h⟩
  · obtain ⟨r, -, h⟩ := pv_at hp hX ht hrecv hg hm hσ he hub hs
    exact ⟨_, Nat.mod_lt _ (by decide), _, j, .inr h⟩

/-- **`MmaFacts.mma_elected`.** -/
theorem mma_mma_elected (ht : Frame.Tracked (ctl p L) X)
    (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false) :
    ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true →
      ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩ := by
  intro g k e hg he hk
  exact won_before hp hX ht hg (mma_mma_role hmr hg he hk) he (.inl hk)

omit hp hX in
/-- **The end of the pipeline is never left** along the trace. -/
theorem late_after {g k : Nat} {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hl : Late d.site) :
    ∀ n (d' : (roleCtl p L g .mma).D),
      Frame.stateAt (ctl p L) X g (k + n) = some (some (.inr ⟨.mma, d'⟩)) →
      ∃ d'' : Mma.D, d' = .inr ⟨(), d''⟩ ∧ Late d''.site := by
  intro n
  induction n with
  | zero =>
    intro d' h
    rw [Nat.add_zero, hσ] at h
    simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact ⟨d, h.symm, hl⟩
  | succ n ih =>
    intro d' h
    rw [← Nat.add_assoc] at h
    rcases step_of h with ⟨-, h'⟩ | ⟨σ, e, hσ', -, hn⟩
    · exact ih d' h'
    rcases σ with s | ⟨i, d0⟩
    · obtain ⟨s', h0⟩ := inl_le (R := roleCtl p L) hσ' (show k ≤ k + n by omega)
      rw [hσ] at h0
      cases h0
    · obtain ⟨rfl, hn'⟩ := br_next_inr_some hn
      obtain ⟨d1, rfl, hl1⟩ := ih _ hσ'
      change (Mma.succ p L g d1 e).map _ = _ at hn'
      rcases hx : Mma.succ p L g d1 e with _ | _ | d2 <;> rw [hx] at hn' <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn'
      exact ⟨d2, hn'.symm, late_step hx hl1⟩

/-- **`MmaFacts.o_last`.** -/
theorem mma_o_last (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
      ∀ {h j f}, h < L.threads → cta L h = cta L g → At X h j f → isMmaEv f = true →
        h = g ∧ j < k := by
  intro g k e sp st hg he hk hmb h j f hh hc hf hkf
  obtain ⟨pcf, kf⟩ := f
  obtain ⟨d0, s0, acc, mask, rfl⟩ : ∃ d0 s0 acc mask, kf = .tc (.mma d0 s0 acc mask) := by
    cases kf <;> simp only [isMmaEv, Bool.false_eq_true] at hkf
    rename_i tk; cases tk <;> simp only [Bool.false_eq_true] at hkf
    exact ⟨_, _, _, _, rfl⟩
  obtain ⟨pce, ke⟩ := e
  simp only at hk
  subst hk
  have hhg : h = g := mma_tc_one hp hX ht hring hmr (i := (h, j)) (i' := (g, k))
    ⟨d0, s0, acc, mask, pcf, hf⟩ (.inr ⟨sp, pce, he⟩) hc
  subst hhg
  refine ⟨rfl, ?_⟩
  obtain ⟨hm, d, c, r, hσ, hs, -, hloc⟩ := commit_full hp hX ht hring hg he rfl
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  have hL : Late d.site := by
    rw [hs]; unfold Late
    fin_cases c <;> fin_cases st <;> simp [Mma.cmO] at ho ⊢ <;> omega
  by_contra hjk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hjk) with rfl | hlt
  · have h2 := hf.symm.trans he
    simp at h2
  obtain ⟨hst', hk', hub'⟩ := mmaEv_kind (e := ⟨pcf, .tc (.mma d0 s0 acc mask)⟩) rfl
  obtain ⟨-, dj, hσj⟩ := in_mma hp hX ht hg hm hf hub' hk'
  obtain ⟨n, rfl⟩ : ∃ n, j = k + n := ⟨j - k, by omega⟩
  obtain ⟨d2, rfl, hl2⟩ := late_after hσ hL n _ hσj
  obtain ⟨t, ins, o, hat, -, hcc, hff⟩ := fires hp hX hf hub' hσj
  have hs2 := ev_mma (Mma.shape hp hat hcc hff) rfl
  unfold Late at hl2
  obtain ⟨site, v⟩ := d2
  cases site <;> simp_all [TraceMma.mmSite, Mma.Site.late]

/-- **`MmaFacts.o0_last`.** -/
theorem mma_o0_last (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false) :
    ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull 0).loc L (cta L g) → ∀ {h j f},
      h < L.threads → cta L h = cta L g → At X h j f → isMmaEv f = true → h = g ∧ j < k :=
  fun hg he hk hmb => mma_o_last hp hX ht hring hmr hg he hk hmb

/-- In an exiting MMA lane, the ordered Q-empty commit is followed by one election and
the other Q-empty commit. -/
theorem q_empty_next (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    {g k pc pcx : Nat} {sp : TcCommit.Spec} (he : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.qEmpty 0).loc L (cta L g))
    (hx : At X g ((X.tr g).length - 1) ⟨pcx, .exit⟩) :
    pc = 2537 ∧ ∃ pc' sp', At X g (k + 2) ⟨pc', .tc (.commit sp')⟩ ∧
      sp'.mbar = (Mb.qEmpty 1).loc L (cta L g) ∧ ¬ ∃ s, X.Commit (g, k + 1) s := by
  change X.get (g, k) = _ at he
  change X.get (g, (X.tr g).length - 1) = _ at hx
  have hg := Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have no_ub {i : Nat} {e : Event} (hi : X.get (g, i) = some e) : ∀ f, e.kind ≠ .ub f := by
    have hl : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hi).1
    rcases Nat.lt_or_eq_of_le (show i ≤ (X.tr g).length - 1 by omega) with h | h
    · exact not_last hX hi (by omega)
    · rw [h, hx] at hi
      cases hi
      nofun
  have shape {i : Nat} {d : Mma.D} {e : Event}
      (hσ : Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
      (hi : X.get (g, i) = some e) : e.pc = d.site.pc ∧ Mma.Ev p L g d e := by
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX hi (no_ub hi) hσ
    exact ⟨EventFrame.fires_source_pc hf, Mma.shape hp hat hc hf⟩
  have advance {i : Nat} {d d' : Mma.D} {e : Event}
      (hσ : Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
      (hi : X.get (g, i) = some e) (hn : Mma.succ p L g d e = some (some d')) :
      Frame.stateAt (ctl p L) X g (i + 1) = some (some (.inr ⟨.mma, .inr ⟨(), d'⟩⟩)) := by
    rw [Frame.stateAt_succ hi, hσ]
    simp [SiteMachine.toMachine, ctl, SiteMachine.branch, roleCtl, Mma.M, Mma.code, hn]
  obtain ⟨hw, d, c, r, hσ, hs, -, hloc⟩ := commit_full hp hX ht hring hg he rfl
  have ho : Mma.cmO r c = 16 := by
    rw [hloc, loc_bl] at hm
    exact (TraceMma.bl_inj.mp hm).trans rfl
  have hc : c = 7 := by
    fin_cases c <;> simp [Mma.cmO] at ho ⊢ <;> omega
  subst c
  have hpc := (shape hσ he).1
  rw [hs] at hpc
  refine ⟨hpc, ?_⟩
  have hk1 : k + 1 < (X.tr g).length := by
    by_contra h
    have hlast : k = (X.tr g).length - 1 := by omega
    rw [hlast, hx] at he
    cases he
  obtain ⟨e, he1⟩ := get_of_lt (X := X) hk1
  let de : Mma.D := { d with site := .ce 8 }
  have hσ1 := advance hσ he (d' := de) (by simp [Mma.succ, hs, Mma.ceNext, de])
  have hE := (shape hσ1 he1).2
  change (∃ inst ld, e.pc = 2538 ∧ e.kind = .elect 4294967295 inst ld) ∨
    (∃ f, e.kind = .ub f) at hE
  obtain ⟨inst, ld, hep, hek⟩ := hE.resolve_right (fun ⟨f, hf⟩ => no_ub he1 f hf)
  have he' : e = ⟨2538, .elect 4294967295 inst ld⟩ := by
    cases e
    simp_all
  subst e
  have hk2 : k + 2 < (X.tr g).length := by
    by_contra h
    have hlast : k + 1 = (X.tr g).length - 1 := by omega
    rw [hlast, hx] at he1
    cases he1
  obtain ⟨i, -, pc0, inst0, he0⟩ := won_before hp hX ht hg hw he (.inr ⟨sp, rfl⟩)
  obtain rfl := elect_same hX hg he1 he0
  let dc : Mma.D := { d with site := .cm 8 }
  have hσ2 := advance hσ1 he1 (d' := dc) (by simp [Mma.succ, de, dc])
  obtain ⟨⟨pc', kind⟩, he2⟩ := get_of_lt (X := X) hk2
  have hE := (shape hσ2 he2).2
  change (∃ s, kind = .tc (.commit s) ∧ _) ∨ (∃ f, kind = .ub f) at hE
  obtain ⟨sp', rfl, -⟩ := hE.resolve_right (fun ⟨f, hf⟩ => no_ub he2 f hf)
  obtain ⟨-, d', c', r', hσ', hs', -, hloc'⟩ := commit_full hp hX ht hring hg he2 rfl
  have hd : d' = dc := by
    have h := hσ'.symm.trans hσ2
    simpa only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  subst d'
  have hc' : c' = 8 := by simpa [dc] using hs'.symm
  subst c'
  refine ⟨pc', sp', he2, ?_, ?_⟩
  · rw [hloc', loc_bl]
    rfl
  · rintro ⟨s, pc1, hec⟩
    rw [he1] at hec
    cases hec

end Facts

open Iface in
/-- At a Q-full poll the lane has yet to pass that stage's poll, and has passed stage 0
if it is polling stage 1. -/
theorem q_poll_prefix (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} (hw : IsMma L g) {e : Event} {st : Fin 2}
    (he : X.get (g, k) = some e) (hpoll : okPoll ((Mb.qFull st).loc L (cta L g)) e = true) :
    polls L X g k (.qFull st) = 0 ∧ (st = 1 → polls L X g k (.qFull 0) = 1) := by
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [okPoll, sourceWaitSuccess, Bool.false_eq_true] at hpoll
  case wait l par ok acq sc =>
    cases ok <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hpoll
    have hg := Frame.lt_of_get hX he
    have hq := in_mma hp hX ht hg hw he (fun _ h => by cases h) rfl
    obtain ⟨d, hσ, hE, -⟩ := pipe_at hp hX hq he (fun _ h => by cases h) rfl
    have hs := ev_wait hE rfl
    have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    have hJ := ledger hp hX hg hl hσ (noUb_of_get hX he)
    obtain ⟨r, hloc, -⟩ := poll_atC hp hJ hs
    rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩
    · simp only [Kind.wait.injEq] at h
      have hOff : Mma.pollO r d.site = (Mb.qFull st).off := by
        rw [h.1, hloc, loc_bl] at hpoll
        exact TraceMma.bl_inj.mp hpoll
      obtain ⟨r', w, hRef⟩ := hJ
      rw [polls_cnt, polls_cnt, hRef.1.acq, hRef.1.acq]
      obtain ⟨site, v⟩ := d
      cases site <;> simp [Mma.isPoll] at hs
      case wt j =>
        fin_cases j <;> fin_cases st <;>
          simp [Mma.pollO, Mb.off, Mma.Site.ord, Mma.acqAt, Mma.pq] at hOff ⊢ <;> omega
      case mw b ld =>
        fin_cases b <;> fin_cases st <;> simp [Mma.pollO, Mb.off] at hOff
    · cases h

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
