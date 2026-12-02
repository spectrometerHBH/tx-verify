-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Kernel.Descent
public import Lemmas.Hw.Step.Object
public import Lemmas.Hw.Step.TcLoad
public import Lemmas.Hw.Step.Drain
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Exec.Quiet.Base
public import Lemmas.Exec.Quiet.StoreDrain
public import Lemmas.Exec.Quiet.Step.DrainInOrder
public import Lemmas.Exec.Quiet.Step.StoreDoneInOrder
public import Lemmas.Hw.Step.DrainInOrder
public import Lemmas.Hw.Step.CommitOrderExtend
public import Lemmas.Hw.Step.WarpElect
public import Lemmas.Hw.Step.Read
public import Assumption.NcReadOnly

@[expose] public section

/-! # The descent step of a thread's next event (V5)

Zero-`Lemmas/Flow` port of `Lemmas/Kernel/Next.lean` over `PTX.V5.SiteMachine mode` and
`PTX.V5.Frame` / `PTX.V5.Descent`. Each stepper takes the assumptions' constraints as
`Assumption.WfQuiet` (`_q`) or, for an event that is not quiet (an exit, a read), the constraints
of its own extension; the `Assumption.WfFree` steppers are their corollaries. Also: exits under a
store-drain constraint, warp elections, writes (identical-value pairs allowed), and commit
arrive-ons performed in order (`Assumption.commitOrderAt`). -/

namespace PTX.V5

open PTX PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A safe execution has no race. -/
theorem noRace_of_safe (hsafe : ¬ Unsafe L K A mem0 X) : ¬ Race L X :=
  fun h => hsafe (.inr (.inr (.inl h)))

/-- A safe execution has no mixed-size conflict. -/
theorem noMixed_of_safe (hsafe : ¬ Unsafe L K A mem0 X) : ¬ Mixed L X :=
  fun h => hsafe (.inr (.inr (.inr (.inl h))))

namespace Descent

open MBarrier AsyncCopy

variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-! ## Constraints kept by quiet extensions

The steppers below take `Assumption.WfQuiet sel L K mem0 A` (the constraints hold of every quiet
extension, `Lemmas/Quiet/Base.lean`) and, for the events that are not quiet, the constraints of
the extension itself. A kernel whose assumptions constrain no execution has them all
(`wfQuiet_of_wfFree`); one whose constraints survive every in-order extension that adds no read
has them through `Assumption.WfStep.wfQuiet`. The conflicts are ordered at the bytes that are
read (`ReadsOrdered`) rather than race-free, so identical-value shared write pairs are allowed. -/

/-- Constraints on no execution hold of every quiet extension. -/
theorem wfQuiet_of_wfFree {sel : Nat → Bool} (hA : Assumption.WfFree L mem0 A) :
    Assumption.WfQuiet sel L K mem0 A :=
  fun _ Y _ _ _ _ a ha => hA a ha Y

section Quiet

variable {sel : Nat → Bool}

/-- The constraints of a thread event appended with no read source, when it reads no memory and
is no exit. -/
theorem wf_snoc_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} {e : Event} (hr : e.kind.readsMem = false) (hx : e.kind.isExit = false) :
    ∀ a ∈ A, a.wf L mem0 (X.snoc g e (fun _ => none)) :=
  hA.quiet hX le_snoc rfl (Execution.quietExt_snoc hr hx)

/-- **A released thread whose template is undefined behaviour steps** (`ub_steps`). -/
theorem ub_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {f : Fault}
    (hout : out K A L g t1 = .ev (.ub f)) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.plain_counted_extension hX hg (.inl hne) hrel hrun hl (o := none) ⟨_, hout, rfl, rfl⟩
    trivial rfl nofun nofun nofun rfl (hX.tmemPairResult.snoc_not_wr nofun)
    (wf_snoc_q hA hX rfl rfl))

/-- **A released pending thread whose machine stopped steps** (`dead_steps`). -/
theorem dead_steps_q {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}
    (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) {h : Nat}
    (hC : ∀ g < L.threads, (C g).Sound) (hp : Frame.Pending L X h)
    (hσ : Frame.stateAt C X h (X.tr h).length = none) (hrel : Step.Released L X h) :
    Steps L K A mem0 Obl rank X o := by
  have hX := hmax.1
  obtain ⟨u, hrun⟩ := Frame.run_some hX hub hp
  have hne : X.tr h ≠ [] := by
    rintro hnil
    rw [hnil, List.length_nil, Frame.stateAt_zero] at hσ
    cases hσ
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead hC hp.1 hrun hσ
  exact ub_steps_q hA hX hp.1 hne hrel hrun hl hout

/-- **A released thread performs a proxy fence, an mbarrier-initialization fence, a CLC response
query or a bulk commit** (`quiet_steps`), in a prefix whose conflicts at read bytes are
ordered. -/
theorem quiet_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    (hord : ReadsOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
      k = .bulkCommit) :
    Steps L K A mem0 Obl rank X o := by
  refine .inl (Step.quiet_counted_extension_reads hX hord hg hne hrel hrun hl ⟨_, hout, hf⟩ ?_ ?_
    (Step.objectAction_snoc_new ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (wf_snoc_q hA hX ?_ ?_) (hsg.snoc hnr hnrmw hnf ?_ ?_ ?_ ?_)) <;>
  rcases hk with ⟨f, s, rfl⟩ | rfl | ⟨q, r, rfl⟩ | rfl <;> first | trivial | (intros; simp_all)

/-- **A released thread initializes or arrives on an mbarrier** (`object_steps`), in a prefix
whose conflicts at read bytes are ordered. -/
theorem object_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    (hord : ReadsOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ l tx c rl sc, k = .arrive l tx c rl sc) ∨ ∃ l c, k = .mbInit l c)
    {mb : Loc} {act : Action} (hnp : ∀ p ok, act ≠ .pollParity p ok)
    (hact : ∀ l, objectAction (X.snoc g ⟨t1.pc, k⟩ (fun _ => none)) X.async l
      (.thread (g, (X.tr g).length)) = if l = mb then some act else none) :
    Steps L K A mem0 Obl rank X o := by
  refine .inl (Step.object_counted_extension_reads hX hord hg hne hrel hrun hl ⟨_, hout, hf⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hnp hact
    (fun _ => hA.quiet hX (Execution.le_trans le_snoc (Execution.le_appendObject ..)) rfl
      ((Execution.quietExt_snoc (r := fun _ => none) ?_ ?_).trans
        (Execution.quietExt_of_tr rfl)))
    (fun _ hw => hsg.snocObject hnr hnrmw hnf ?_ ?_ ?_ ?_ hw)) <;>
  rcases hk with ⟨l, tx, c, rl, sc, rfl⟩ | ⟨l, c, rfl⟩ <;>
    first
      | exact Kind.WaitFree.mk trivial (fun _ h => by cases h)
      | trivial
      | (intros; simp_all)

/-- **A pending thread at an mbarrier wait steps** (`mbar_wait_steps`). -/
theorem mbar_wait_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hub : ¬ HasUb X)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {m : Loc} {pcw par : Nat}
    {Q : MbarScope → Prop}
    (hpoll : ∀ t, Run K A L g {} (X.tr g) (some t) → ∀ ok : Bool, ∃ t1 u sc,
      Relation.ReflTransGen (Tau K A L g) t t1 ∧
      EStep K A L g t1 ⟨pcw, .wait m par ok true sc⟩ (some u) ∧ (ok = false → Q sc))
    {before : State} (hstate : stateBefore (X.objects m) (X.objects m).length = some before)
    (hblk : ∀ sc, Q sc → before.phase % 2 = par % 2 →
      Maximal L K A mem0 (Step.failedPoll X g pcw par m true sc before) →
      ∃ o', Obl (Step.failedPoll X g pcw par m true sc before) o' ∧
        rank (Step.failedPoll X g pcw par m true sc before) o' < rank X o) :
    Steps L K A mem0 Obl rank X o := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hp
  have hasm : ∀ (ok : Bool) {sc' : MbarScope}, ∀ a ∈ A, ∀ {rec : Record Ref},
      rec.id = .thread (g, (X.tr g).length) →
      a.wf L mem0 (X.snocObject g ⟨pcw, .wait m par ok true sc'⟩ (fun _ => none) m rec) :=
    fun _ _ a ha _ _ => hA.quiet hX (Execution.le_trans le_snoc (Execution.le_appendObject ..))
      rfl ((Execution.quietExt_snoc (r := fun _ => none) rfl).trans
        (Execution.quietExt_of_tr rfl)) a ha
  by_cases hready : before.phase % 2 ≠ par % 2
  · obtain ⟨t1, u, sc, hl, he, -⟩ := hpoll t hrun true
    exact .inl (Step.poll_counted_extension hX hg hne hrel (hasm true) hrun hl he
      hstate hready)
  · push Not at hready
    obtain ⟨t1, u, sc, hl, he, hq⟩ := hpoll t hrun false
    have hYmax := Step.failed_poll_maximal hmax hg hne hrel (hasm false) hrun hl he hstate
    obtain ⟨o', hobl, hlt⟩ := hblk sc (hq rfl) hready hYmax
    exact .inr ⟨_, o', hYmax, hobl, hlt⟩

/-- **A released thread performs a warp-collective `tcgen05` instruction** (`coll_steps`). -/
theorem coll_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} {u : Option TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {pc : Nat} {k : TcKind}
    (he : EStep K A L g t1 ⟨pc, .tc k⟩ u) (hcoll : isTcColl ⟨pc, .tc k⟩ = true)
    (hres : Tmem.Pair.ResultOk L (X.snoc g ⟨pc, .tc k⟩ (fun _ => none)))
    (hread : TcMma.ReadOk L A (X.snoc g ⟨pc, .tc k⟩ (fun _ => none))) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.tccoll_counted_extension hX hg hne hrel hrun hl he hcoll hres hread
    (wf_snoc_q hA hX rfl rfl))

/-- **A released thread arrives on a named barrier** (`bar_steps`). -/
theorem bar_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {id : Nat} {count : Option Nat} {g : Nat} (hg : g < L.threads)
    (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    (he : EStep K A L g t1 ⟨t1.pc, .bar id count⟩ u) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.bar_counted_extension hX hg hne hrel (wf_snoc_q hA hX rfl rfl) hrun hl he)

/-- **A released thread performs a plain event that reads no memory and is no exit**, e.g. a
shared write: a counted extension. No race-freedom is asked of the prefix, so the write may be
one of an identical-value pair (`SameValueWrites`, `IsFinal.of_identical_writers`). -/
theorem plain_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} {e : Event} {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    (he : EStep K A L g t1 e u) (hp : e.kind.Plain) (hk : e.kind.isTma = false)
    (hns : ∀ m a b c recv ok, e.kind ≠ .shfl m a b c recv ok)
    (hrm : e.kind.readsMem = false) (hx : e.kind.isExit = false) (hcnt : e.counts = true)
    (hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none))) :
    Steps L K A mem0 Obl rank X o := by
  refine .inl (Step.plain_counted_extension hX hg hne hrel hrun hl he hp hk hns ?_ ?_ hcnt hres
    (wf_snoc_q hA hX hrm hx))
  · intro a bs h
    rw [h] at hrm
    cases hrm
  · intro a o n h
    rw [h] at hrm
    cases hrm

/-- **A released thread performs a shared or global write** (`plain_steps_q`). -/
theorem write_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} {pc : Nat} {a : Acc} {bs : List Byte}
    {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    (he : EStep K A L g t1 ⟨pc, .wr a bs⟩ u) (hnr : a.release = false)
    (hres : Tmem.Pair.ResultOk L (X.snoc g ⟨pc, .wr a bs⟩ (fun _ => none))) :
    Steps L K A mem0 Obl rank X o :=
  plain_steps_q hA hX hg hne hrel hrun hl he hnr hnr nofun rfl rfl rfl hres

/-- **A released thread exits**, given the constraints of the execution with its exit appended
(an exit is not quiet: a store-drain constraint asks the thread's stores to have drained). -/
theorem exit_steps (hX : Consistent L K A mem0 X) {g : Nat} (hg : g < L.threads)
    (hne : X.tr g ≠ [] ∨ Step.Launched L X g) (hrel : Step.Released L X g) {t t1 : TState}
    {pc : Nat} {u : Option TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) (he : EStep K A L g t1 ⟨pc, .exit⟩ u)
    (hexit : ∀ a ∈ A, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ (fun _ => none))) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.plain_counted_extension hX hg hne hrel hrun hl he trivial rfl nofun nofun nofun rfl
    (hX.tmemPairResult.snoc_not_wr nofun) hexit)

/-- **A released thread exits**, when the constraints survive every in-order extension that adds
no read (`Assumption.WfStep`): an exit reads no memory. -/
theorem exit_steps_s (hA : Assumption.WfStep sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} {pc : Nat} {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    (he : EStep K A L g t1 ⟨pc, .exit⟩ u) : Steps L K A mem0 Obl rank X o :=
  exit_steps hX hg hne hrel hrun hl he
    (hA.quiet hX le_snoc rfl (Execution.noNewRead_snoc rfl))

/-- **Every thread of a maximal execution has drained its tensor stores** (`Maximal.drainedQ`),
when the stores' bytes have visible sources. -/
theorem drained_q (hA : Assumption.WfQuiet sel L K mem0 A) (hmax : Maximal L K A mem0 X)
    (hsg : SyncGuarded L K X)
    (hss : ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧
      s.reduce = none ∧ Step.StoreDone.VisibleReadSources L X i s)
    (select : Nat → Bool) (g : Nat) : TensorStore.Drained select X g := by
  intro i _ ⟨pc, a, s, hi, _⟩
  by_contra hn
  have hfull : ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true :=
    fun ⟨o, ho, hf⟩ => hn ⟨o, ho, ((hmax.1.store i o ho).2.2.complete hf).1⟩
  obtain ⟨hv, hred, hsrc⟩ := hss i a s ⟨pc, hi⟩
  exact hmax.not_grows
    (Step.StoreDone.pending_issue_visible_inOrderQ hA hmax.1 ⟨a, pc, hi⟩ hv hfull hsrc hsg hred)

/-- **A released thread of a maximal execution exits under a store-drain constraint**: `hexit`
gives the constraints of the exit extension once the thread's selected stores have drained
(for the drain constraint itself, `TensorStore.ReadsDrainedBeforeExit.snoc_exit`), and the
stores have drained by `drained_q`. -/
theorem exit_steps_drained (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hsg : SyncGuarded L K X)
    (hss : ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧
      s.reduce = none ∧ Step.StoreDone.VisibleReadSources L X i s)
    {select : Nat → Bool} {g : Nat} (hg : g < L.threads)
    (hne : X.tr g ≠ [] ∨ Step.Launched L X g) (hrel : Step.Released L X g) {t t1 : TState}
    {pc : Nat} {u : Option TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) (he : EStep K A L g t1 ⟨pc, .exit⟩ u)
    (hexit : TensorStore.Drained select X g →
      ∀ a ∈ A, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ (fun _ => none))) :
    Steps L K A mem0 Obl rank X o :=
  exit_steps hmax.1 hg hne hrel hrun hl he (hexit (drained_q hA hmax hsg hss select g))

/-- **A released thread reads memory**, given a source for each byte and the constraints of the
read extension (a read is not quiet: an input read-only constraint asks what it returns). -/
theorem read_steps (hX : Consistent L K A mem0 X) {g : Nat} (hg : g < L.threads)
    (hne : X.tr g ≠ []) (hrel : Step.Released L X g) {t t1 : TState} {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    {pc : Nat} {r : Nat → Option Ref} {a : Acc} {bs : List (Option Byte)}
    (he : EStep K A L g t1 ⟨pc, .rd a bs⟩ u) (hread : NewRead L mem0 X g ⟨pc, .rd a bs⟩ r a bs)
    (hasm : ∀ a' ∈ A, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r)) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.read_counted_extension hX hg hne hrel hrun hl he hread hasm)

/-- **A whole warp performs an election** under quiet-kept constraints: an election reads no
memory and is no exit. -/
theorem elect_steps_q (hA : Assumption.WfQuiet sel L K mem0 A) (hX : Consistent L K A mem0 X)
    {g pc mask leader : Nat} (hg : g < L.threads)
    (hfull : ∀ lane, electMember mask lane → ∃ h, SameWarp L g h ∧ laneOf L h = lane)
    (hmem : ∀ h, SameWarp L g h → electMember mask (laneOf L h))
    (hlead : electMember mask leader)
    (hdet : ∀ e pc' inst l, SameWarp L g e.1 → X.Elect e pc' mask inst l → l = leader)
    (hst : ∀ h, SameWarp L g h → X.tr h ≠ [] ∨ Step.Launched L X h)
    (hrel : ∀ h, SameWarp L g h → Step.Released L X h)
    (hrun : ∀ h, SameWarp L g h → ∀ inst, ∃ t t1 u, Run K A L h {} (X.tr h) (some t) ∧
      Relation.ReflTransGen (Tau K A L h) t t1 ∧ EStep K A L h t1 ⟨pc, .elect mask inst leader⟩ u) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.elect_counted_extension hX hg hfull hmem hlead hdet hst hrel hrun fun _ =>
    hA.quiet hX le_appendLanes rfl
      (Execution.quietExt_appendLanes (fun _ => rfl) (fun _ => rfl)))

/-! ### Commit arrive-ons in order -/

/-- **The commit-order constraint (`Assumption.commitOrderAt`) survives every extension that
performs its commit arrive-ons in order** at sites `sel` covering its own. -/
theorem commitOrderAt_wf_ext {name why : String} {sites : List Nat}
    (hsel : ∀ pc, sites.contains pc = true → sel pc = true) (hX : Consistent L K A mem0 X)
    (hwf : (Assumption.commitOrderAt name sites why).wf L mem0 X) {Y : Execution}
    (hle : X.le Y) (hord : X.NotifiedInOrder sel Y) :
    (Assumption.commitOrderAt name sites why).wf L mem0 Y :=
  Assumption.commitPerformedAt_extend hsel hwf hX.tcCommit hle hord

/-- **The read-only input constraint (`Assumption.ncReadOnly`) survives every quiet
extension**: it adds no `nc` read and keeps the initial bytes. -/
theorem ncReadOnly_wf_quiet {name why : String} {sites : List Nat} {Y : Execution}
    (hwf : (Assumption.ncReadOnly name sites why).wf L mem0 X) (hq : X.QuietExt Y) :
    (Assumption.ncReadOnly name sites why).wf L mem0 Y := by
  intro e pc a bs he hs
  have h := hwf e pc a bs (hq.noRead e _ he rfl) hs
  simp only [Execution.initialByte] at h ⊢
  rw [hq.initial]
  exact h

/-- **A commit's arrive-on steps** (`tc_notify_counted_inOrderQ`): at a target rank it has not
performed, once the operations it tracks have completed and the previous commit of its thread,
when at a site in `sel`, has performed its arrive-on at that rank. -/
theorem commit_notify_steps_q (hA : Assumption.WfQuiet sel L K mem0 A)
    (hX : Consistent L K A mem0 X) {i : EvId} {s : TcCommit.Spec} {r : Fin 16} {m : Loc}
    (hi : X.Commit i s) (ht : TcCommit.target s r = some m) (hn : r ∉ X.tcNotified i)
    (hd : ∀ x, AsyncCopy.TracksMma X x i → X.async.mmaDone x = true)
    (hprev : ∀ (j pc : Nat) (sp : TcCommit.Spec), X.get (i.1, j) = some ⟨pc, .tc (.commit sp)⟩ →
      sel pc = true → j < i.2 → (∀ k, j < k → k < i.2 → ¬ ∃ s, X.Commit (i.1, k) s) →
      r ∈ X.tcNotified (i.1, j)) :
    Steps L K A mem0 Obl rank X o :=
  .inl (tc_notify_counted_inOrderQ hA hX hi ht hn hd hprev)

/-- **A maximal execution has no open commit arrive-on** (`Maximal.commit_notified_inOrderQ`):
an obligation that names one steps vacuously. -/
theorem commit_open_steps_q (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X)
    (hprev : ∀ (g j j' pc pc' : Nat) (sp sp' : TcCommit.Spec) (r : Fin 16) (m : Loc),
      X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → sel pc = true →
      X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ → j < j' →
      TcCommit.target sp' r = some m → ∃ m', TcCommit.target sp r = some m')
    {i : EvId} {s : TcCommit.Spec} {r : Fin 16} {mb : Loc}
    (hi : X.Commit i s) (ht : TcCommit.target s r = some mb)
    (hs : ∀ x, AsyncCopy.TracksMma X x i → X.async.mmaStarted x = true)
    (hn : r ∉ X.tcNotified i) : Steps L K A mem0 Obl rank X o :=
  (hn (Maximal.commit_notified_inOrderQ hA hmax hprev hi ht hs)).elim

end Quiet

/-! ## Constraint-free kernels -/

/-- **A released thread whose template is undefined behaviour steps**: it performs it. -/
theorem ub_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X) {g : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g) {t t1 : TState}
    (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {f : Fault}
    (hout : out K A L g t1 = .ev (.ub f)) : Steps L K A mem0 Obl rank X o :=
  ub_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hX hg hne hrel hrun hl hout

/-- **A released pending thread whose machine stopped steps**: it performs the undefined
behaviour its run reaches (`Frame.end_dead`). -/
theorem dead_steps {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}
    (hA : Assumption.WfFree L mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) {h : Nat}
    (hC : ∀ g < L.threads, (C g).Sound) (hp : Frame.Pending L X h)
    (hσ : Frame.stateAt C X h (X.tr h).length = none) (hrel : Step.Released L X h) :
    Steps L K A mem0 Obl rank X o :=
  dead_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hmax hub hC hp hσ hrel

/-- **A released thread performs a proxy fence, an mbarrier-initialization fence, a CLC response
query or a bulk commit**: an event that uses no mbarrier object, no Tensor Core and no memory,
and adds no waiting edge. -/
theorem quiet_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
      k = .bulkCommit) :
    Steps L K A mem0 Obl rank X o :=
  quiet_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hX
    (.of_safe (noMixed_of_safe hsafe) (noRace_of_safe hsafe) hst) hsg hnr hnrmw hnf hg hne hrel
    hrun hl hout hf hk

/-- **A released thread initializes or arrives on an mbarrier**, recording `act` on the object
`mb` it names, with the object's checked record. -/
theorem object_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ l tx c rl sc, k = .arrive l tx c rl sc) ∨ ∃ l c, k = .mbInit l c)
    {mb : Loc} {act : Action} (hnp : ∀ p ok, act ≠ .pollParity p ok)
    (hact : ∀ l, objectAction (X.snoc g ⟨t1.pc, k⟩ (fun _ => none)) X.async l
      (.thread (g, (X.tr g).length)) = if l = mb then some act else none) :
    Steps L K A mem0 Obl rank X o :=
  object_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hX
    (.of_safe (noMixed_of_safe hsafe) (noRace_of_safe hsafe) hst) hsg hnr hnrmw hnf hg hne hrel
    hrun hl hout hf hk hnp hact

/-- **A pending thread at an mbarrier wait steps**: a poll of a ready barrier is a counted
extension; otherwise the execution with a failed poll appended is maximal, and `hblk` gives an
open obligation of smaller rank there. -/
theorem mbar_wait_steps (hA : Assumption.WfFree L mem0 A) (hub : ¬ HasUb X)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {m : Loc} {pcw par : Nat}
    {Q : MbarScope → Prop}
    (hpoll : ∀ t, Run K A L g {} (X.tr g) (some t) → ∀ ok : Bool, ∃ t1 u sc,
      Relation.ReflTransGen (Tau K A L g) t t1 ∧
      EStep K A L g t1 ⟨pcw, .wait m par ok true sc⟩ (some u) ∧ (ok = false → Q sc))
    {before : State} (hstate : stateBefore (X.objects m) (X.objects m).length = some before)
    (hblk : ∀ sc, Q sc → before.phase % 2 = par % 2 →
      Maximal L K A mem0 (Step.failedPoll X g pcw par m true sc before) →
      ∃ o', Obl (Step.failedPoll X g pcw par m true sc before) o' ∧
        rank (Step.failedPoll X g pcw par m true sc before) o' < rank X o) :
    Steps L K A mem0 Obl rank X o :=
  mbar_wait_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hub hmax hp hrel hne hpoll
    hstate hblk

/-- **A released thread performs a warp-collective `tcgen05` instruction**, possibly its first
event, given the Tensor Memory allocator result and read obligation of the extended execution. -/
theorem coll_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X) {g : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g) (hrel : Step.Released L X g)
    {t t1 : TState} {u : Option TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {pc : Nat} {k : TcKind}
    (he : EStep K A L g t1 ⟨pc, .tc k⟩ u) (hcoll : isTcColl ⟨pc, .tc k⟩ = true)
    (hres : Tmem.Pair.ResultOk L (X.snoc g ⟨pc, .tc k⟩ (fun _ => none)))
    (hread : TcMma.ReadOk L A (X.snoc g ⟨pc, .tc k⟩ (fun _ => none))) :
    Steps L K A mem0 Obl rank X o :=
  coll_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hX hg hne hrel hrun hl he hcoll
    hres hread

/-- **A released thread arrives on a named barrier**, possibly as its first event. -/
theorem bar_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X) {id : Nat}
    {count : Option Nat} {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} {u : Option TState}
    (hrun : Run K A L g {} (X.tr g) (some t)) (hl : Relation.ReflTransGen (Tau K A L g) t t1)
    (he : EStep K A L g t1 ⟨t1.pc, .bar id count⟩ u) : Steps L K A mem0 Obl rank X o :=
  bar_steps_q (wfQuiet_of_wfFree (sel := fun _ => true) hA) hX hg hne hrel hrun hl he

end Descent

end

end PTX.V5
