-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Shfl
public import Lemmas.Hw.Step.TcLoad
public import Lemmas.Exec.Order.GuardSnoc

@[expose] public section

/-! # Progress at a `tcgen05` instruction (V5)

Zero-`Lemmas/Flow` descent steppers over `PTX.V5.SiteMachine mode` for the `tcgen05` events of
one thread: the event is appended alone, the warp's rendezvous of a warp-collective event being
the readiness of the event as the thread's last event.

* `tcIssue_steps`: an event of the thread's own lane (an MMA, a commit, a copy or a shift;
  `isTcColl` false), in a safe prefix (`Step.tc_counted_extension`).
* `tcColl_steps`: a warp-collective event other than a load (an allocation, deallocation or
  relinquish, a store, a load or store wait; `Step.tccoll_counted_extension`). Appending an event
  that writes no memory keeps the Tensor Memory allocator results, so no premise about them is
  asked.
* `tcLd_steps`: a Tensor Memory load returning the values each cell's last write left
  (`Step.tc_load_counted_extension`); `tcLd_steps_lastWrote` takes those values
  (`Step.loadVals`).
* `tc_site_steps`: the first two from a followed state whose site template is a `tcgen05`
  template other than a load, or undefined behaviour. -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core TcMma

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- **A released thread that has started issues a `tcgen05` event of its own lane**, in a safe
prefix whose writes, read-modify-writes and fences carry no release semantics. -/
theorem tcIssue_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {k : TcKind} {u : TState}
    (hout : out K A L g t1 = .ev (.tc k u)) (hcoll : isTcColl ⟨t1.pc, .tc k⟩ = false) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.tc_counted_extension hX (fun h => hsafe (.inr (.inr (.inr (.inl h)))))
    (fun h => hsafe (.inr (.inr (.inl h)))) hst hg hne hrel hrun hl ⟨_, hout, rfl, rfl⟩ hcoll
    (fun a ha => hA a ha _) (hsg.snoc hnr hnrmw hnf nofun nofun nofun nofun))

/-- **A released thread performs a warp-collective `tcgen05` event other than a load**, possibly
as its first event once its cluster is launched. -/
theorem tcColl_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {k : TcKind} {u : TState}
    (hout : out K A L g t1 = .ev (.tc k u)) (hcoll : isTcColl ⟨t1.pc, .tc k⟩ = true)
    (hld : ∀ ta vals sh, k ≠ .ld ta vals sh) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.tccoll_counted_extension hX hg hne hrel hrun hl ⟨_, hout, rfl, rfl⟩ hcoll
    (hX.tmemPairResult.snoc_not_wr nofun) (hX.tcRead_snoc_tc hld) (fun a ha => hA a ha _))

/-- **A released thread that has started performs a Tensor Memory load**, returning values `vals`
of the template's length, each slot the whole word its cell's last write left. -/
theorem tcLd_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {address n : Nat} {sh : TcShape}
    {k : List Value → TState} (hout : out K A L g t1 = .ev (.tcLd address n sh k))
    {vals : List Value} (hlen : vals.length = n)
    (hvals : ∀ j v, j < vals.length → LastWrote L A X (tcDataCell L g sh address j) v →
      vals[j]? = some v ∧ v.bytes = 4) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.tc_load_counted_extension hX hg hne hrel hrun hl ⟨_, hout, vals, hlen, rfl, rfl⟩
    hvals (fun a ha => hA a ha _))

/-- **A released thread that has started performs a Tensor Memory load** returning the words the
cells' last writes left (`Step.loadVals`), when those are whole words. -/
theorem tcLd_steps_lastWrote (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    (hsg : SyncGuarded L K X) (hinj : LayoutInjective X) {g : Nat} (hg : g < L.threads)
    (hne : X.tr g ≠ []) (hrel : Step.Released L X g) {t t1 : TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    {address n : Nat} {sh : TcShape} {k : List Value → TState}
    (hout : out K A L g t1 = .ev (.tcLd address n sh k))
    (hword : ∀ j v, j < n → LastWrote L A X (tcDataCell L g sh address j) v → v.bytes = 4) :
    Steps L K A mem0 Obl rank X o :=
  tcLd_steps hA hX hg hne hrel hrun hl hout Step.loadVals_length fun j v hj hv => by
    rw [Step.loadVals_length] at hj
    exact ⟨Step.loadVals_spec hX hsg hinj hj hv, hword j v hj hv⟩

/-- A `tcgen05` template other than a load. -/
def TcTmpl : Tmpl → Prop
  | .tc k _ => ∀ ta vals sh, k ≠ .ld ta vals sh
  | _ => False

/-- **Progress at a `tcgen05` site other than a load.** A released pending thread that has
started, at a followed state whose site template is a `tcgen05` template other than a load or
undefined behaviour, steps, in a safe prefix whose writes, read-modify-writes and fences carry no
release semantics. -/
theorem tc_site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat}
    (hp : Frame.Pending L X g) (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {d : (C g).D}
    (hσ : Frame.stateAt C X g (X.tr g).length = some (some d))
    (hfire : ∀ t ins, (C g).AtD d t → (C g).inv d → K.code[(C g).pc d]? = some ins →
      (∃ f, eventTmpl A L g t ins.op = .ub f) ∨ TcTmpl (eventTmpl A L g t ins.op)) :
    Steps L K A mem0 Obl rank X o := by
  refine site_steps hA hmax (fun h => hsafe (.inl h)) hC hp hrel (.inl hne) hσ
    (fun _ => TcTmpl) hfire ?_
  intro t t1 m hrun hl hout hm
  cases m with
  | tc k u =>
    cases hcoll : isTcColl ⟨t1.pc, .tc k⟩
    · exact tcIssue_steps hA hmax.1 hsafe hst hsg hnr hnrmw hnf hp.1 hne hrel hrun hl hout hcoll
    · exact tcColl_steps hA hmax.1 hp.1 (.inl hne) hrel hrun hl hout hcoll hm
  | _ => exact hm.elim

end

end PTX.V5.Descent
