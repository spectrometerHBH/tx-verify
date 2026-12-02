-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Kernel.Descent
public import Lemmas.Hw.Step.Issue
public import Lemmas.Hw.Step.WarpShfl
public import Lemmas.Hw.Step.Drain

@[expose] public section

/-! # Progress at a warp shuffle (V5)

Zero-`Lemmas/Flow` descent steppers over `PTX.V5.SiteMachine mode` for the warp collectives
whose lanes are appended together, and their instance for `shfl.sync`.

* `site_next`: a pending thread at a followed state reaches, by local steps, either undefined
  behaviour or its site instruction's template.
* `ub_steps_launched`: a released thread whose run reaches undefined behaviour performs it,
  possibly as its first event once its cluster is launched.
* `site_steps`: the generic single-thread step. A released pending thread at a followed state
  whose site template is undefined behaviour or satisfies `P` steps, given the step at `P`.
* `warp_site_steps`: the generic warp-collective step. A thread `g` whose warp lanes are each
  either at a site of the class `S` (then pending, released and started or launched) or are an
  obligation of smaller rank (`hlow`) steps, when the site templates of the lanes satisfy `P`
  or are undefined behaviour (`hfire`) and the lanes reaching `P` templates are appended
  together (`hbatch`).
* `shfl_steps`: the instance for a shuffle of mode `m` at `pc`
  (`Step.shfl_counted_extension`). -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core Classical

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- **The next event of a pending thread at a followed state**: by local steps its run reaches
undefined behaviour or a concrete state of the machine state, whose template is its site
instruction's event. -/
theorem site_next (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (hub : ¬ HasUb X) {h : Nat} (hp : Frame.Pending L X h) {d : (C h).D}
    (hσ : Frame.stateAt C X h (X.tr h).length = some (some d)) :
    ∃ t t1, Run K A L h {} (X.tr h) (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
      ((∃ f, out K A L h t1 = .ev (.ub f)) ∨
        ((C h).AtD d t1 ∧ (C h).inv d ∧ ∃ ins, K.code[(C h).pc d]? = some ins ∧
          out K A L h t1 = .ev (eventTmpl A L h t1 ins.op))) := by
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hp
  rcases Frame.end_at_or_dead hC hp.1 hrun hσ with
    ⟨t1, ins, hl, hat, hinv, hc, hout⟩ | ⟨t1, f, hl, hout⟩
  · exact ⟨t, t1, hrun, hl, .inr ⟨hat, hinv, ins, hc, hout⟩⟩
  · exact ⟨t, t1, hrun, hl, .inl ⟨f, hout⟩⟩

/-- **A released thread whose run reaches undefined behaviour performs it**, possibly as its first
event once its cluster is launched. -/
theorem ub_steps_launched (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {f : Fault}
    (hout : out K A L g t1 = .ev (.ub f)) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.plain_counted_extension hX hg hne hrel hrun hl (o := none) ⟨_, hout, rfl, rfl⟩
    trivial rfl nofun nofun nofun rfl (hX.tmemPairResult.snoc_not_wr nofun) (fun a ha => hA a ha _))

/-- **The generic single-thread site step.** A released pending thread at a followed state `d`
steps when its site template is undefined behaviour or satisfies `P` (`hfire`), and the thread
steps once its run reaches, by local steps, a template satisfying `P` (`hstep`). -/
theorem site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ [] ∨ Step.Launched L X g) {d : (C g).D}
    (hσ : Frame.stateAt C X g (X.tr g).length = some (some d)) (P : TState → Tmpl → Prop)
    (hfire : ∀ t ins, (C g).AtD d t → (C g).inv d → K.code[(C g).pc d]? = some ins →
      (∃ f, eventTmpl A L g t ins.op = .ub f) ∨ P t (eventTmpl A L g t ins.op))
    (hstep : ∀ t t1 m, Run K A L g {} (X.tr g) (some t) →
      Relation.ReflTransGen (Tau K A L g) t t1 → out K A L g t1 = .ev m → P t1 m →
      Steps L K A mem0 Obl rank X o) :
    Steps L K A mem0 Obl rank X o := by
  obtain ⟨t, t1, hrun, hl, hk⟩ := site_next hC hmax.1 hub hp hσ
  rcases hk with ⟨f, hout⟩ | ⟨hat, hinv, ins, hc, hout⟩
  · exact ub_steps_launched hA hmax.1 hp.1 hne hrel hrun hl hout
  · rcases hfire t1 ins hat hinv hc with ⟨f, hf⟩ | hP
    · exact ub_steps_launched hA hmax.1 hp.1 hne hrel hrun hl (hout.trans (by rw [hf]))
    · exact hstep t t1 _ hrun hl hout hP

/-- **The generic warp-collective step.** Thread `g`'s warp lanes are each at a site of the class
`S` or are below `o` (`hlow`). A lane at such a site is pending, released, and has started or its
cluster is launched (`hlane`); its site template is undefined behaviour or satisfies `P`
(`hfire`). Then `g` steps: some lane performs its undefined behaviour, or the warp's lanes, each
reaching a template satisfying `P` by local steps, are appended together (`hbatch`). -/
theorem warp_site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat}
    (S : (h : Nat) → (C h).D → Prop) (P : Nat → TState → Tmpl → Prop)
    (hlane : ∀ h, SameWarp L g h → ∀ d, Frame.stateAt C X h (X.tr h).length = some (some d) →
      S h d → Frame.Pending L X h ∧ Step.Released L X h ∧ (X.tr h ≠ [] ∨ Step.Launched L X h))
    (hfire : ∀ h, SameWarp L g h → ∀ d t ins,
      Frame.stateAt C X h (X.tr h).length = some (some d) → S h d → (C h).AtD d t →
      (C h).inv d → K.code[(C h).pc d]? = some ins →
      (∃ f, eventTmpl A L h t ins.op = .ub f) ∨ P h t (eventTmpl A L h t ins.op))
    (hlow : ∀ h, SameWarp L g h →
      ¬ (∃ d, Frame.stateAt C X h (X.tr h).length = some (some d) ∧ S h d) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hbatch : (∀ h, SameWarp L g h → Step.Released L X h ∧
      (X.tr h ≠ [] ∨ Step.Launched L X h) ∧ ∃ t t1 m, Run K A L h {} (X.tr h) (some t) ∧
      Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev m ∧ P h t1 m) →
      ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L) :
    Steps L K A mem0 Obl rank X o := by
  have hX := hmax.1
  by_cases hall : ∀ h, SameWarp L g h →
      ∃ d, Frame.stateAt C X h (X.tr h).length = some (some d) ∧ S h d
  · have hnext : ∀ h, SameWarp L g h → ∃ t t1, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧
        ((∃ f, out K A L h t1 = .ev (.ub f)) ∨
          ∃ m, out K A L h t1 = .ev m ∧ P h t1 m) := by
      intro h hw
      obtain ⟨d, hσ, hs⟩ := hall h hw
      obtain ⟨hp, -, -⟩ := hlane h hw d hσ hs
      obtain ⟨t, t1, hrun, hl, hk⟩ := site_next hC hX hub hp hσ
      refine ⟨t, t1, hrun, hl, ?_⟩
      rcases hk with hu | ⟨hat, hinv, ins, hc, hout⟩
      · exact .inl hu
      · rcases hfire h hw d t1 ins hσ hs hat hinv hc with ⟨f, hf⟩ | hP
        · exact .inl ⟨f, hout.trans (by rw [hf])⟩
        · exact .inr ⟨_, hout, hP⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.ub f)
    · obtain ⟨h, hw, t, t1, f, hrun, hl, hout⟩ := hubl
      obtain ⟨d, hσ, hs⟩ := hall h hw
      obtain ⟨hp, hrel, hne⟩ := hlane h hw d hσ hs
      exact ub_steps_launched hA hX hp.1 hne hrel hrun hl hout
    · refine .inl (hbatch fun h hw => ?_)
      obtain ⟨d, hσ, hs⟩ := hall h hw
      obtain ⟨-, hrel, hne⟩ := hlane h hw d hσ hs
      obtain ⟨t, t1, hrun, hl, hk⟩ := hnext h hw
      rcases hk with ⟨f, hout⟩ | ⟨m, hout, hP⟩
      · exact (hubl ⟨h, hw, t, t1, f, hrun, hl, hout⟩).elim
      · exact ⟨hrel, hne, t, t1, m, hrun, hl, hout, hP⟩
  · push Not at hall
    obtain ⟨h, hw, hn⟩ := hall
    obtain ⟨o', hobl, hlt⟩ := hlow h hw fun ⟨d, hσ, hs⟩ => hn d hσ hs
    exact .inr ⟨X, o', hmax, hobl, hlt⟩

/-- A shuffle template of mode `m` at `pc`. -/
def ShflAt (pc : Nat) (m : ShflMode) (t : TState) : Tmpl → Prop
  | .shfl m' _ _ _ _ => t.pc = pc ∧ m' = m
  | _ => False

/-- **Progress at a warp shuffle.** Thread `g`'s warp lanes are each at a shuffle site of the
class `S` or below `o`; a lane at such a site is pending, released and started or launched, and
its site template is undefined behaviour or a shuffle of mode `m` at `pc` (the operands may differ
by lane). Then `g` steps: some lane performs its undefined behaviour or the warp performs one
shuffle instance (`Step.shfl_counted_extension`). -/
theorem shfl_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) (hb : L.block % 32 = 0) {g : Nat}
    (hg : g < L.threads) (S : (h : Nat) → (C h).D → Prop) (pc : Nat) (m : ShflMode)
    (hlane : ∀ h, SameWarp L g h → ∀ d, Frame.stateAt C X h (X.tr h).length = some (some d) →
      S h d → Frame.Pending L X h ∧ Step.Released L X h ∧ (X.tr h ≠ [] ∨ Step.Launched L X h))
    (hfire : ∀ h, SameWarp L g h → ∀ d t ins,
      Frame.stateAt C X h (X.tr h).length = some (some d) → S h d → (C h).AtD d t →
      (C h).inv d → K.code[(C h).pc d]? = some ins →
      (∃ f, eventTmpl A L h t ins.op = .ub f) ∨ ShflAt pc m t (eventTmpl A L h t ins.op))
    (hlow : ∀ h, SameWarp L g h →
      ¬ (∃ d, Frame.stateAt C X h (X.tr h).length = some (some d) ∧ S h d) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o) :
    Steps L K A mem0 Obl rank X o := by
  refine warp_site_steps hA hmax hub hC S (fun _ t => ShflAt pc m t) hlane hfire hlow ?_
  intro hall
  have hex : ∀ h, ∃ q : Value × Nat × Nat, SameWarp L g h → ∃ t t1 k,
      Run K A L h {} (X.tr h) (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
      out K A L h t1 = .ev (.shfl m q.1 q.2.1 q.2.2 k) ∧ t1.pc = pc := by
    intro h
    by_cases hw : SameWarp L g h
    · obtain ⟨-, -, t, t1, tm, hrun, hl, hout, hP⟩ := hall h hw
      cases tm with
      | shfl m' a b c k =>
        obtain ⟨hpc, rfl⟩ := hP
        exact ⟨(a, b, c), fun _ => ⟨t, t1, k, hrun, hl, hout, hpc⟩⟩
      | _ => exact hP.elim
    · exact ⟨(.bits 32 0, 0, 0), fun h' => (hw h').elim⟩
  choose q hq using hex
  refine Step.shfl_counted_extension hmax.1 hb (pc := pc) (m := m) (fun h => (q h).1)
    (fun h => (q h).2.1) (fun h => (q h).2.2) hg (fun h hw => (hall h hw).2.1)
    (fun h hw => (hall h hw).1) ?_ (fun _ _ a ha => hA a ha _)
  intro h hw recv ok
  obtain ⟨t, t1, k, hrun, hl, hout, hpc⟩ := hq h hw
  exact ⟨t, t1, _, hrun, hl, _, hout, recv, ok, by rw [hpc], rfl⟩

end

end PTX.V5.Descent
