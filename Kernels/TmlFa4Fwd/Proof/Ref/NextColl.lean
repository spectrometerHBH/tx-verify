-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Next
public import Lemmas.V5.Progress.Warp
public import Lemmas.V5.Progress.Bar
public import Lemmas.V5.Progress.SetMaxReg
public import Lemmas.V5.Progress.Tc1
public import Lemmas.V5.NotEvent
public import Lemmas.Hw.Step.RegIssueAny
public import Lemmas.Exec.Execution.EventFrameBase
public import Lemmas.Hw.Tmem.Tmem1ReadyG
public import Lemmas.Hw.Tmem.Tmem1Ready
public import Lemmas.Hw.Step.TmemPair
public import Lemmas.Hw.Step.TcLoad
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Quiet.Base
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma

public section

/-! # The warp steps of a pending thread (`Ref/NextColl.lean`)

The warp fields of `Next.NextPrem` (`start`, `coll`, `reg`, `tc`, `tmem`, `arrive`) reduced to
one time-table premise about the lanes of a warp (`WarpLag`) and the few role facts no lag can
give (`CollFacts`). A lane `h` of `g`'s warp that does not join `g`'s collective is **behind**
`g` (`Behind`): pending and earlier in the time table, so it ranks below `g`, released or
blocked (`behind_steps`).

* A released shuffle, election, warp barrier or ballot: the warp's lanes join the collective
  (released, at a template of the same static part at the same pc) or one is behind
  (`WarpLag.coll`); joined, the warp performs it (`V5.Progress.coll_batch`, constraints by
  `Assumptions.wfStep`: the lanes' events read no memory).
* A released register request, `tcgen05` operation (issued by one lane), or a template the
  code has no instruction for (mode votes, reductions, matches, `activemask`, matrix
  operations): proved here. A Tensor Memory load and the allocation's address store need role
  facts (`CollFacts`).
* Blocked: a register request (`setMaxReg_blocked_steps`), a warp-collective `tcgen05` event
  (`TcWait`'s missing lane) and an unrecorded `bar.arrive` (`bar_arrive_steps`) step by a lane
  that is behind; the paired Tensor Memory operations are `CollFacts.tmem`.
* A thread without events is at a joined collective (`WarpLag.start`, the startup's first
  shuffle). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.NextColl
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next

noncomputable section

/-! ## Lanes behind and lanes joining -/

/-- **Thread `h` is behind thread `g`**: pending and earlier in `TmlFa4Fwd`'s time table. -/
@[expose] def Behind (p : Params) (L : Launch) (X : Execution) (g h : Nat) : Prop :=
  Frame.Pending L X h ∧ threadTime (timed p L) X h < threadTime (timed p L) X g

/-- **Thread `h` joins a warp collective** of static part `s` at `pc`: pending, released, and by
local steps from the end of its trace at a template of that part at `pc`. -/
@[expose] def JoinsAt (L : Launch) (X : Execution) (h pc : Nat) (s : CollShape) : Prop :=
  Frame.Pending L X h ∧ Step.Released L X h ∧ ∃ t t1 m,
    Run kernel Assumptions.all L h {} (X.tr h) (some t) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L h) t t1 ∧
    out kernel Assumptions.all L h t1 = .ev m ∧ t1.pc = pc ∧ tmplShape m = some s

/-- A released pending thread whose followed end state reaches the template `tm` (`ReleasedAt`
without the started condition). -/
@[expose] def AtTmpl (p : Params) (L : Launch) (X : Execution) (g : Nat) (tm : Tmpl) : Prop :=
  Frame.Pending L X g ∧ Step.Released L X g ∧
    ∃ (σ : (ctl p L g).D) (t t1 : TState),
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) ∧
      Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1 ∧ (ctl p L g).AtD σ t1 ∧
      (ctl p L g).inv σ ∧ out kernel Assumptions.all L g t1 = .ev tm

/-! ## The premises -/

/-- **The lag of a warp's lanes** under `TmlFa4Fwd`'s time table: at a warp collective, every
lane of the warp joins it or is behind. -/
structure WarpLag (p : Params) (L : Launch) (X : Execution) : Prop where
  /-- A thread without events joins a collective (the startup's first shuffle). -/
  start : ∀ {g}, Frame.Pending L X g → X.tr g = [] → ∃ pc s, JoinsAt L X g pc s
  /-- At a collective of static part `s` (a full mask): every lane joins it or is behind. -/
  coll : ∀ {g pc} {s : CollShape}, JoinsAt L X g pc s →
    s.Full ∧ ∀ h, SameWarp L g h → JoinsAt L X h pc s ∨ Behind p L X g h
  /-- At a blocked register request: a lane without the matching request is behind. -/
  reg : ∀ {g l}, Frame.Pending L X g → ¬ Step.Released L X g → RegWait L X g → l < 32 →
    (∀ j, ¬ SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1) (warpLane L g l, j)) →
    Behind p L X g (warpLane L g l)
  /-- At a blocked warp-collective `tcgen05` event: a lane without its event is behind. -/
  tc : ∀ {g k h}, Frame.Pending L X g → ¬ Step.Released L X g →
    X.TcK (g, (X.tr g).length - 1) k → h < L.threads → SameWarp L g h →
    (∀ j, ¬ X.TcK (h, j) k) → Behind p L X g h
  /-- At an unrecorded `bar.arrive`: the barrier's group and sources, and a lane of the warp
  that has not made its arrival of the thread's ordinal has not exited and is earlier
  (`V5.Progress.bar_arrive_steps`). -/
  arrive : ∀ {g pc id} {cnt : Option Nat}, Frame.Pending L X g → ¬ Step.Released L X g →
    X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .arrive⟩ →
    ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id ∧
      ∀ y, y < L.block → y / 32 = g % L.block / 32 →
        (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
          ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
        (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
          threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g

/-- **The role facts of the warp steps** that no lag gives: the values of a Tensor Memory load,
the allocation's address store, and the paired Tensor Memory operations. -/
structure CollFacts (p : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- A Tensor Memory load template steps (its values are the cells' last whole words). -/
  tcLd : ∀ {g a n sh k}, AtTmpl p L X g (.tcLd a n sh k) → StepsAt p L m X g
  /-- A `tcgen05` template of a load kind steps. -/
  tcLdKind : ∀ {g a vals sh u}, AtTmpl p L X g (.tc (.ld a vals sh) u) → StepsAt p L m X g
  /-- The allocation's address store steps. -/
  allocStore : ∀ {g dst u}, AtTmpl p L X g (.tcAllocStore dst u) → StepsAt p L m X g
  /-- A blocked paired Tensor Memory operation steps. -/
  tmem : ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g →
    (TmemOpen L X g ∨ PublishWait L X g) → StepsAt p L m X g

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Basic facts -/

/-- No thread issues a CLC request, so every cluster counts as launched. -/
theorem launched (hX : Consistent L kernel Assumptions.all m X) (g : Nat) :
    Step.Launched L X g :=
  fun ⟨_, _, _, h⟩ => (noClcIssue hX h).elim

/-- The constraints of `Assumptions.all` survive every in-order extension without a read, for
any commit sites. -/
theorem wfStep_true :
    Assumption.WfStep (fun _ => true) L kernel m Assumptions.all :=
  fun X Y hX hle hord hr => Assumptions.wfStep X Y hX hle
    (fun e r h1 h2 j pc sp hg _ hj hk => hord e r h1 h2 j pc sp hg rfl hj hk) hr

/-- A thread ranks at least twice its time. -/
theorem rank_ge (g : Nat) : 2 * threadTime (timed p L) X g ≤ rank (timed p L) X (.thread g) := by
  simp only [rank]; split <;> omega

/-- **A thread with a lane behind it steps**: the lane ranks below it. -/
theorem behind_steps (hmax : Maximal L kernel Assumptions.all m X) {g h : Nat}
    (hb : Behind p L X g h) : StepsAt p L m X g :=
  .inr ⟨X, .thread h, hmax, hb.1, lt_of_lt_of_le (rank_lt_of_time_lt hb.2) (rank_ge g)⟩

/-- A released thread at a template that is a warp collective of static part `s` joins it. -/
theorem joins_of_tmpl {g : Nat} {tm : Tmpl} {s : CollShape} (h : AtTmpl p L X g tm)
    (hs : tmplShape tm = some s) : ∃ pc, JoinsAt L X g pc s := by
  obtain ⟨hpd, hrel, σ, t, t1, -, hrun, hl, -, -, hout⟩ := h
  exact ⟨t1.pc, hpd, hrel, t, t1, tm, hrun, hl, hout, rfl, hs⟩

/-! ## Warp collectives -/

/-- **A joined collective steps**: the warp performs it, or a lane is behind. -/
theorem joined_steps (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hW : WarpLag p L X) {g pc : Nat} {s : CollShape} (hj : JoinsAt L X g pc s) :
    StepsAt p L m X g := by
  have hX := hmax.1
  obtain ⟨hfull, hall⟩ := hW.coll hj
  by_cases hb : ∃ h, SameWarp L g h ∧ Behind p L X g h
  · obtain ⟨h, -, hbh⟩ := hb
    exact behind_steps hmax hbh
  push Not at hb
  have hjn : ∀ h, SameWarp L g h → JoinsAt L X h pc s := fun h hs =>
    (hall h hs).resolve_right (hb h hs)
  have hblk : L.block % 32 = 0 := by rw [hp.block]
  refine .inl (coll_batch (pc := pc) hX hblk hj.1.1 hfull (fun h hs => ?_)
    (fun h _ => .inr (launched hX h))
    (fun ds ev hr => Assumptions.wfStep X _ hX le_appendLanes
      (Execution.notifiedInOrder_of_eq rfl) (noNewRead_appendLanes hr))
    (fun h hs => (hjn h hs).2.1))
  obtain ⟨-, -, t, t1, m', hr, hl, hout, hpc, hsh⟩ := hjn h hs
  exact ⟨t, t1, m', hr, hl, hout, hpc, hsh⟩

/-! ## Templates the code has no instruction for -/

/-- The event classes of the warp templates the code has none of. -/
@[expose] def absentClass : EventClass → Bool
  | .voteMode | .redux | .match_ | .activemask | .matrix => true
  | _ => false

private theorem absentCode : checkSliceExcludes kernel.code absentClass = true := by
  decide +kernel

/-- An instruction of the code fires no event of an absent class. -/
theorem not_absent {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins) {t : TState}
    {g : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hk : ∀ c, EventInClass c e.kind → absentClass c = true) : False := by
  have hall := List.all_eq_true.mp absentCode ins (List.mem_of_getElem? hc)
  have := hk _ (fires_eventClass hf)
  simp [this] at hall

/-- The site template of a followed state. -/
theorem site_tmpl (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {σ : (ctl p L g).D}
    {t : TState} (hat : (ctl p L g).AtD σ t) (hinv : (ctl p L g).inv σ) {tm : Tmpl}
    (hout : out kernel Assumptions.all L g t = .ev tm) :
    ∃ ins, kernel.code[t.pc]? = some ins ∧ tm = eventTmpl Assumptions.all L g t ins.op := by
  obtain ⟨ins, hc, hout'⟩ := SiteMachine.site_out (ctl_sound hp hg) hat hinv
  rw [hout] at hout'
  refine ⟨ins, ?_, by injection hout'⟩
  rw [(ctl p L g).atD_pc hat]; exact hc

/-! ## Released warp templates -/

/-- **A released thread at a warp-collective template steps.** -/
theorem coll_steps (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hst : StrongOrdered L X)
    (hW : WarpLag p L X) (hF : CollFacts p L m X) {g : Nat} {tm : Tmpl}
    (hA : AtTmpl p L X g tm) (hc : collTmpl tm = true) : StepsAt p L m X g := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  obtain ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ := hA
  have hg := hpd.1
  have hjoin : ∀ {s}, tmplShape tm = some s → StepsAt p L m X g := fun hs' => by
    obtain ⟨pc, hj⟩ := joins_of_tmpl ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ hs'
    exact joined_steps hp hmax hW hj
  have habs : ∀ e o, Fires t1.pc tm e o → (∀ c, EventInClass c e.kind → absentClass c = true) →
      StepsAt p L m X g := fun e o hf hk => by
    obtain ⟨ins, hci, rfl⟩ := site_tmpl hp hg hat hinv hout
    exact (not_absent hci hf hk).elim
  have hwf : ∀ {ev : Event}, ev.kind.readsMem = false → ev.kind.isExit = false →
      ∀ a ∈ Assumptions.all, a.wf L m (X.snoc g ev (fun _ => none)) :=
    fun hr hx => V5.Descent.wf_snoc_q wfQuiet hX hr hx
  cases tm with
  | shfl md a b c k => exact hjoin (s := .shfl md b c) rfl
  | elect mask k => exact hjoin (s := .elect mask) rfl
  | warpBar mask u => exact hjoin (s := .warpBar mask) rfl
  | vote mask a k => exact hjoin (s := .vote mask) rfl
  | voteMode md mask a k =>
    exact habs ⟨t1.pc, .voteMode md mask a false⟩ (some (k false)) ⟨false, rfl, rfl⟩
      fun c h => by cases c <;> first | rfl | exact (h : False).elim
  | redux op sg mask a k =>
    exact habs ⟨t1.pc, .redux op sg mask a 0⟩ (some (k 0)) ⟨0, rfl, rfl⟩
      fun c h => by cases c <;> first | rfl | exact (h : False).elim
  | match_ all wide mask a k =>
    exact habs ⟨t1.pc, .match_ all wide mask a 0 false⟩ (some (k 0 false)) ⟨0, false, rfl, rfl⟩
      fun c h => by cases c <;> first | rfl | exact (h : False).elim
  | activemask k =>
    exact habs ⟨t1.pc, .activemask 0⟩ (some (k 0)) ⟨0, rfl, rfl⟩
      fun c h => by cases c <;> first | rfl | exact (h : False).elim
  | matrix op own k =>
    exact habs ⟨t1.pc, .matrix op own []⟩ (some (k [])) ⟨[], rfl, rfl⟩
      fun c h => by cases c <;> first | rfl | exact (h : False).elim
  | setMaxReg inc n u =>
    by_cases h0 : X.tr g = []
    · obtain ⟨pc, s, hj⟩ := hW.start hpd h0
      exact joined_steps hp hmax hW hj
    · exact .inl (Step.reg_issue_extension_any (inst := 0) hX hg h0 hrel.ready hrun hl
        ⟨_, hout, 0, rfl, rfl⟩ (hwf rfl rfl))
  | tc k u =>
    by_cases hld : ∃ a vals sh, k = .ld a vals sh
    · obtain ⟨a, vals, sh, rfl⟩ := hld
      exact hF.tcLdKind ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩
    push Not at hld
    cases hcoll : isTcColl ⟨t1.pc, .tc k⟩
    · by_cases h0 : X.tr g = []
      · obtain ⟨pc, s, hj⟩ := hW.start hpd h0
        exact joined_steps hp hmax hW hj
      have hsg : SyncGuarded L kernel X :=
        guardedOfTmaSafe hX fun hT => hsafe (.inr (.inr (.inr (.inr (.inr (.inl hT))))))
      exact .inl (Step.tc_counted_extension hX (fun h => hsafe (.inr (.inr (.inr (.inl h)))))
        (fun h => hsafe (.inr (.inr (.inl h)))) hst hg h0 hrel hrun hl ⟨_, hout, rfl, rfl⟩
        hcoll (hwf rfl rfl) (hsg.snoc (fun _ _ _ _ he => noReleasingStore hX he)
          (fun _ _ _ _ _ he => (noAtomicEvent hX he).elim) (fun _ _ _ => noThreadFence hX)
          nofun nofun nofun nofun))
    · exact .inl (Step.tccoll_counted_extension hX hg (.inr (launched hX g)) hrel hrun hl
        ⟨_, hout, rfl, rfl⟩ hcoll (hX.tmemPairResult.snoc_not_wr nofun)
        (hX.tcRead_snoc_tc fun a vals sh h => hld a vals sh h) (hwf rfl rfl))
  | tcLd a n sh k => exact hF.tcLd ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩
  | tcAllocStore dst u =>
    exact hF.allocStore ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩
  | _ => simp [collTmpl] at hc

/-! ## Blocked warp waits -/

/-- A lane behind a thread is an obligation of smaller rank. -/
theorem behind_lt {g h : Nat} (hb : Behind p L X g h) :
    ∃ o', PTX.Descent.Obl L X o' ∧ rank (timed p L) X o' < rank (timed p L) X (.thread g) :=
  ⟨.thread h, hb.1, lt_of_lt_of_le (rank_lt_of_time_lt hb.2) (rank_ge g)⟩

/-- **A blocked register request steps**: a lane without the matching request is behind. -/
theorem reg_steps (hmax : Maximal L kernel Assumptions.all m X) (hW : WarpLag p L X) {g : Nat}
    (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : RegWait L X g) :
    StepsAt p L m X g := by
  obtain ⟨pc, inc, n, inst, hq, hnot⟩ := hw
  exact V5.Descent.setMaxReg_blocked_steps hmax hq hnot fun l hl hno =>
    behind_lt (hW.reg hpd hnr ⟨pc, inc, n, inst, hq, hnot⟩ hl hno)

/-- **A blocked warp-collective `tcgen05` event steps**: a lane without its event is behind. -/
theorem tc_steps (hmax : Maximal L kernel Assumptions.all m X) (hW : WarpLag p L X) {g : Nat}
    (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : TcWait L X g) :
    StepsAt p L m X g := by
  obtain ⟨k, -, hk, hall⟩ := hw
  push Not at hall
  obtain ⟨h, hh, hs, hno⟩ := hall
  exact behind_steps hmax (hW.tc hpd hnr hk hh hs hno)

/-- A safe execution has no CTA-barrier fault. -/
theorem noCtaBarFault (hsafe : ¬ Unsafe L kernel Assumptions.all m X) : ¬ CtaBarFault L X :=
  fun h => hsafe (by
    unfold Unsafe
    iterate 23 apply Or.inr
    exact Or.inl h)

/-- **An unrecorded `bar.arrive` steps** (`V5.Progress.bar_arrive_steps`). -/
theorem arrive_steps (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hW : WarpLag p L X) {g : Nat}
    (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : ArriveWait L X g) :
    StepsAt p L m X g := by
  obtain ⟨pc, id, cnt, hlast, hrec⟩ := hw
  obtain ⟨q, hG, hS, hlag⟩ := hW.arrive hpd hnr hlast
  exact bar_arrive_steps wfStep_true (noCtaBarFault (hs.2 X hmax.1)) hmax hpd hnr
    ⟨pc, id, cnt, hlast, hrec⟩ hlast hG hS hlag

/-! ## The warp fields of `NextPrem` -/

/-- **`NextPrem` from the warp lag**, the role facts of the warp steps, and the fields that are
not warp steps (`strong`, `poll`, `issue`). -/
theorem nextPrem_of (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hW : WarpLag p L X) (hF : CollFacts p L m X)
    (hstrong : StrongOrdered L X)
    (hpoll : ∀ {g mb par acq sc} {k : Bool → TState},
      ReleasedAt p L X g (.wait mb par k acq sc) → PollSite L X g)
    (hissue : ∀ {g tm}, ReleasedAt p L X g tm → handled tm = false → collTmpl tm = false →
      StepsAt p L m X g) :
    NextPrem p L m X where
  strong := hstrong
  start := fun hpd h0 => by
    obtain ⟨pc, s, hj⟩ := hW.start hpd h0
    exact joined_steps hp hmax hW hj
  poll := hpoll
  coll := fun hR hc => by
    obtain ⟨hpd, hrel, -, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ := hR
    exact coll_steps hp hs hmax hstrong hW hF ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩
      hc
  issue := hissue
  reg := fun hpd hnr hw => reg_steps hmax hW hpd hnr hw
  tc := fun hpd hnr hw => tc_steps hmax hW hpd hnr hw
  tmem := fun hpd hnr hw => hF.tmem hpd hnr hw
  arrive := fun hpd hnr hw => arrive_steps hs hmax hW hpd hnr hw


/-! ## The role facts of the warp steps

`CollFacts` from the thread facts: a Tensor Memory load returns the words the cells' last writes
left (`tcLd_steps`: whole words, `tmem_words`, by the MMA kind and the `.32x32b` stores), no
template is a `tcgen05` load kind (`eventTmpl_ne_tcLdKind`), the allocation's address store
writes column 0 (`allocStore_steps`, `Tmem.One.alloc_zero`), and a blocked paired Tensor Memory
operation steps (`tmem_blocked_steps`) given the lag at the address store (`PublishLag`). -/
private theorem collI_ofExec_ne {w : Tmpl} (hw : ∀ f, w ≠ .ub f) {x : Exec Tmpl}
    (hx : EventFrame.AllOk (fun m => m ≠ w) x) : ofExec x ≠ w := by
  cases x with
  | error f => exact (hw f).symm
  | ok m => exact hx

/-- **No instruction's template is a `tcgen05` load kind**: loads are `tcLd` templates. -/
theorem eventTmpl_ne_tcLdKind {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {a : Nat} {vals : List Value} {sh : TcShape} {u : TState} :
    eventTmpl A L g t op ≠ .tc (.ld a vals sh) u := by
  intro h
  have hf : Fires 0 (eventTmpl A L g t op) ⟨0, .tc (.ld a vals sh)⟩ (some u) := by
    rw [h]; exact ⟨rfl, rfl⟩
  have hc := fires_eventClass hf
  cases op <;> simp only [opEventClass, EventInClass] at hc
  case mem a' =>
    generalize a'.kind = k at hc
    cases k <;> exact hc.elim
  case warp w =>
    generalize w.kind = k at hc
    cases k <;> try (rename_i vm _; cases vm)
    all_goals exact hc.elim
  case fence f => cases f <;> exact hc.elim
  case tcLd ds ta shape red =>
    have key : tcTmpl L g t (.tcLd ds ta shape red) ≠ .tc (.ld a vals sh) u := by
      cases shape <;> simp only [tcTmpl] <;> apply collI_ofExec_ne (fun f h => by cases h) <;>
        (repeat' first
          | trivial
          | (apply EventFrame.allOk_bind; intro _)
          | split) <;>
        (intro h; cases h)
    have key' : ∀ pc, (tcTmpl L g t (.tcLd ds ta shape red)).thenWaitLd pc ≠
        .tc (.ld a vals sh) u := by
      intro pc
      generalize tcTmpl L g t (.tcLd ds ta shape red) = m at key
      cases m <;> first | exact key | (intro h; cases h)
    simp only [eventTmpl, tcLdTmpl] at h
    split at h
    · split at h
      · exact key' _ h
      · cases h
    · exact key h

/-- **A `.32x32b` Tensor Memory store event stores 4-byte words** (the template's check). -/
theorem tcSt_words {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {a : Nat} {vals : List Value}
    (hf : Fires pc (eventTmpl A L g t op) e o) (he : e.kind = .tc (.st a vals .s32x32b)) :
    ∀ v ∈ vals, v.bytes = 4 := by
  have hc := fires_eventClass hf
  rw [he] at hc
  cases op <;> simp only [opEventClass, EventInClass] at hc
  case mem a' =>
    generalize a'.kind = k at hc
    cases k <;> exact hc.elim
  case warp w =>
    generalize w.kind = k at hc
    cases k <;> try (rename_i vm _; cases vm)
    all_goals exact hc.elim
  case fence f => cases f <;> exact hc.elim
  case tcSt ta ss sh =>
    have key : ∀ (u : TState) (x : Exec Tmpl), EventFrame.AllOk (fun m => Fires pc m e o →
        ∀ v ∈ vals, v.bytes = 4) x → Fires pc (ofExec x) e o → ∀ v ∈ vals, v.bytes = 4 := by
      intro u x hx hfx
      cases x with
      | error f => obtain ⟨h1, -⟩ := hfx; rw [h1] at he; cases he
      | ok m => exact hx hfx
    have hT : ∀ u : TState, Fires pc (tcTmpl L g u (.tcSt ta ss sh)) e o →
        ∀ v ∈ vals, v.bytes = 4 := by
      intro u hu
      cases sh <;> simp only [tcTmpl] at hu <;> refine key u _ ?_ hu <;>
        (repeat' first
          | trivial
          | (apply EventFrame.allOk_bind; intro _)
          | split) <;>
        (intro hf'; obtain ⟨rfl, -⟩ := hf'
         simp only [Kind.tc.injEq, TcKind.st.injEq, reduceCtorEq, and_false, and_true] at he)
      all_goals (intro v hv; obtain ⟨-, h2⟩ := he; rw [← h2] at hv
                 exact of_decide_eq_true (List.all_eq_true.mp ‹_› v hv))
    simp only [eventTmpl, tcStTmpl] at hf
    split at hf
    · split at hf
      · split at hf
        · obtain ⟨rfl, -⟩ := hf; cases he
        · obtain ⟨rfl, -⟩ := hf; cases he
      · exact hT _ hf
    · exact hT _ hf


/-- **Every MMA of the kernel is a `bf16 × bf16 → f32` MMA** (`Tm.Qk`, `Tm.Pv`). -/
theorem mma_kind (hX : Consistent L kernel Assumptions.all m X) (ht : Iface.ThreadFacts L X)
    {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) : s.descriptor.kind = .f16 .bf16 .f32 := by
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := i
  have hg := Frame.lt_of_get hX he
  have hm := ht.mma.mma_role hg he rfl
  obtain ⟨st, -, u, j, hq | hq⟩ := ht.mma.mma hg hm he rfl
  · obtain ⟨pc', da, db, h⟩ := hq.issue
    rw [he] at h
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at h
    rw [h.2.2.1]; rfl
  · obtain ⟨pc', db, h⟩ := hq.issue
    rw [he] at h
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at h
    rw [h.2.2.1]; rfl

/-- **Every Tensor Memory write leaves a 4-byte word in its cell**: an MMA result is a
single-precision float, a `.32x32b` store stores words, and the kernel has no copy or shift. -/
theorem tmem_words (hX : Consistent L kernel Assumptions.all m X) (ht : Iface.ThreadFacts L X)
    {s : EvId} {cell : TcMma.Cell} {v : Value} (h : TcMma.Wrote L Assumptions.all X s cell v) :
    v.bytes = 4 := by
  have hmk : TcMma.Kind.f16 .bf16 .f32 ∈ Assumptions.arithScope.mma := List.mem_singleton.mpr rfl
  rcases h with h | ⟨a, vals, sh, j, ⟨pc, hs⟩, hj, -⟩ | ⟨c, -, -, -, -, -, -, ⟨pc, hcp⟩, -⟩ |
    ⟨-, -, ⟨⟨sp, ⟨pc, hsp⟩, -⟩, -⟩, -⟩
  · have hf : ∃ r, v = .float .f32 r := by
      cases h with
      | overwrite hi _ _ ha =>
        exact TcMma.eval_f16 (mma_kind hX ht hi) (by rw [mma_kind hX ht hi]; exact hmk) ha
      | accumulate hi _ _ _ _ ha =>
        exact TcMma.eval_f16 (mma_kind hX ht hi) (by rw [mma_kind hX ht hi]; exact hmk) ha
      | accumulateStored hi _ _ _ _ ha =>
        exact TcMma.eval_f16 (mma_kind hX ht hi) (by rw [mma_kind hX ht hi]; exact hmk) ha
    obtain ⟨r, rfl⟩ := hf
    rfl
  · obtain ⟨g, k⟩ := s
    have hg := Frame.lt_of_get hX hs
    obtain rfl := ht.sched.ldst_shape hg (.inr hs)
    rcases V5.Core.get_source hX hs with ⟨f, hb⟩ | ⟨t, ins, o, -, -, hf⟩
    · cases hb
    · exact tcSt_words hf rfl v (List.mem_of_getElem? hj)
  · obtain ⟨g, k⟩ := s
    exact (ht.mma.no_cp c (Frame.lt_of_get hX hcp) hcp rfl).elim
  · obtain ⟨g, k⟩ := s
    exact (ht.mma.no_shift sp (Frame.lt_of_get hX hsp) hsp rfl).elim

/-- **A Tensor Memory load template steps**: each slot returns the word its cell's last write
left (`Step.loadVals`; unique by the injective layouts, a whole word by `tmem_words`). -/
theorem tcLd_steps (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Iface.ThreadFacts L X)
    (ha : Iface.AsyncFacts L m X) (hW : WarpLag p L X) {g a n : Nat} {sh : TcShape}
    {k : List Value → TState} (hA : AtTmpl p L X g (.tcLd a n sh k)) : StepsAt p L m X g := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  obtain ⟨hpd, hrel, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ := hA
  by_cases h0 : X.tr g = []
  · obtain ⟨pc, s, hj⟩ := hW.start hpd h0
    exact joined_steps hp hmax hW hj
  have hsg : SyncGuarded L kernel X :=
    guardedOfTmaSafe hX fun hT => hsafe (.inr (.inr (.inr (.inr (.inr (.inl hT))))))
  refine .inl (Step.tc_load_counted_extension hX hpd.1 h0 hrel hrun hl
    (o := some (k (Step.loadVals L Assumptions.all X g sh a n)))
    ⟨_, hout, _, Step.loadVals_length, rfl, rfl⟩ ?_ (V5.Descent.wf_snoc_q wfQuiet hX rfl rfl))
  intro j v hj hv
  rw [Step.loadVals_length] at hj
  exact ⟨Step.loadVals_spec hX hsg ha.layout hj hv, by
    obtain ⟨s, hs', -⟩ := hv
    exact tmem_words hX ht hs'⟩

/-- **A `tcgen05` load-kind template is impossible** (loads are `tcLd` templates). -/
theorem tcLdKind_steps (hp : Pre p L m) {g a : Nat} {vals : List Value} {sh : TcShape}
    {u : TState} (hA : AtTmpl p L X g (.tc (.ld a vals sh) u)) : StepsAt p L m X g := by
  obtain ⟨hpd, -, σ, t, t1, -, -, -, hat, hinv, hout⟩ := hA
  obtain ⟨ins, -, htm⟩ := site_tmpl hp hpd.1 hat hinv hout
  exact (eventTmpl_ne_tcLdKind htm.symm).elim

/-- **The allocation's address store steps**: lane 0 writes column 0, the column of every
recorded allocation (`Tmem.One.alloc_zero`). -/
theorem allocStore_steps (hmax : Maximal L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) {g : Nat} {dst : Loc} {u : TState}
    (hA : AtTmpl p L X g (.tcAllocStore dst u)) : StepsAt p L m X g := by
  have hX := hmax.1
  obtain ⟨hpd, hrel, σ, t, t1, -, hrun, hl, -, -, hout⟩ := hA
  refine V5.Descent.write_steps_q wfQuiet hX hpd.1 (.inr (launched hX g)) hrel hrun hl
    (u := some u) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl ?_
  apply hX.tmemPairResult.snoc
  intro pc a bs he _ pc' grp dst' n hget cta x base hx hwi hwa
  simp only [Event.mk.injEq, Kind.wr.injEq] at he
  obtain ⟨-, -, rfl⟩ := he
  rw [(Tmem.One.alloc_zero hX ht.mma.tmem1 hx n base hwa).2]

/-- **The lag at an allocation's result store**: a lane 0 whose last event is the allocation a
lane of its warp waits on, for its address store, is no later than that lane (MMA startup
states: lane 0 at `.wr`, the other lanes after the dispatch). -/
@[expose] def PublishLag (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g h j : Nat} {pc : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat},
    Frame.Pending L X g → ¬ Step.Released L X g → laneOf L g ≠ 0 → SameWarp L g h →
    laneOf L h = 0 → j + 1 = (X.tr h).length →
    X.get (h, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
    X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
    threadTime (timed p L) X h ≤ threadTime (timed p L) X g

/-- **A blocked paired Tensor Memory operation steps**: an operation the allocator has not
performed is performed once its warp has made it, else a lane without it is behind; an
allocation waiting for its warp's address store waits for lane 0, which stores (or is earlier,
`PublishLag`). -/
theorem tmem_blocked_steps (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Iface.ThreadFacts L X)
    (hW : WarpLag p L X) (hpub : PublishLag p L X) {g : Nat} (hpd : Frame.Pending L X g)
    (hnr : ¬ Step.Released L X g) (hw : TmemOpen L X g ∨ PublishWait L X g) :
    StepsAt p L m X g := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  have hg := hpd.1
  have hal : ¬ AlignedMismatch L kernel X := fun h =>
    hsafe (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  rcases hw with ⟨pc, grp, dst, act, he, hrr⟩ | ⟨pc, grp, dst, n, he, hrr, hno⟩
  · have hperf : ¬ Tmem.Pair.Performed L X (g, (X.tr g).length - 1) := fun hP =>
      hrr ⟨hP, fun _ => Tmem.One.covered_of_performed hX ht.mma.tmem1 hP⟩
    have hk : X.TcK (g, (X.tr g).length - 1)
        (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
    by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
        ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)
    · obtain ⟨c, r, hR⟩ :=
        Tmem.One.entry_readyG hX ht.mma.tmem1 hp.launch.1 hal hg he hperf hk hall
      obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
        (wfQuiet.quiet hX Tmem.Pair.le_recordEntry rfl (Execution.quietExt_of_tr rfl))
      exact .inl ⟨Y, hY, hle, hsize⟩
    · push Not at hall
      obtain ⟨h, hh, hsw, hnh⟩ := hall
      exact behind_steps hmax (hW.tc hpd hnr hk hh hsw hnh)
  · by_cases hl0 : laneOf L g = 0
    · exact (hnr ⟨fun _ _ _ _ => Tmem.Pair.ReturnReady.ready hX.tmemPair he hrr
        fun _ _ h => (h hl0).elim⟩).elim
    obtain ⟨cta, r, hr, lane, hlane⟩ := hrr.1
    obtain ⟨-, -, -, hwlt, hget, kk, hkk⟩ := (hX.tmemPair.1 cta).1 r hr
    have hgl := hget lane
    rw [hlane, he] at hgl
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hgl
    obtain ⟨hpc, hgrp, hdst, hreq⟩ := hgl
    rw [← hpc, ← hgrp, ← hdst, ← hreq] at hget
    have hg0 := hget 0
    have hk0 := hkk 0
    simp only [Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero] at hg0 hk0
    have hgeq : g = r.own.cta * L.block + r.own.warp * 32 + lane.val := by
      simp only [Tmem.Pair.WarpRequest.event, Prod.mk.injEq] at hlane
      exact hlane.1.symm
    have hb := hp.block
    have hh0t : r.own.cta * L.block + r.own.warp * 32 < L.threads := Frame.lt_of_get hX hg0
    have hlane0 : laneOf L (r.own.cta * L.block + r.own.warp * 32) = 0 := by
      simp only [laneOf, hb]; omega
    have hlt32 := lane.isLt
    have hsw : SameWarp L g (r.own.cta * L.block + r.own.warp * 32) := by
      rw [hb] at hwlt
      refine ⟨⟨hg, hh0t, ?_⟩, ?_⟩ <;> rw [hgeq, hb] <;> omega
    have hsw' : SameWarp L (r.own.cta * L.block + r.own.warp * 32) g :=
      ⟨⟨hh0t, hg, hsw.1.2.2.symm⟩, hsw.2.symm⟩
    obtain ⟨d, hd⟩ : ∃ d, dst = some d := ⟨_, ht.mma.alloc_dst hg he⟩
    have hdw : d = Iface.wordLoc L (Iface.cta L g) := by
      have := ht.mma.alloc_dst hg he
      rw [hd] at this; exact Option.some.inj this
    rw [hd] at he hget hg0
    have hj0 : r.own.indices 0 < (X.tr (r.own.cta * L.block + r.own.warp * 32)).length :=
      len_of_get hg0
    rcases Nat.lt_or_ge (r.own.indices 0 + 1)
      (X.tr (r.own.cta * L.block + r.own.warp * 32)).length with hlt | hge
    · obtain ⟨bs, hst⟩ := ht.mma.alloc_store hh0t (by simpa [Iface.lane, laneOf] using hlane0)
        hg0 hlt
      refine (hno ⟨(_, r.own.indices 0 + 1), d, hsw', hlane0, by rw [hdw]; rfl,
        by rw [hdw]; rfl, r.own.indices 0, pc, grp, n, kk, _, rfl, hg0, he, hk0, ?_, hst⟩).elim
      rw [← hlane]; exact hkk lane
    · have hjl : r.own.indices 0 = (X.tr (r.own.cta * L.block + r.own.warp * 32)).length - 1 := by
        omega
      have hT := hpub hpd hnr hl0 hsw hlane0 (by omega) hg0 he
      have hne : X.tr g ≠ [] := by
        have := len_of_get he
        intro h0; simp [h0] at this
      have hg0' := hg0
      rw [hjl] at hg0'
      have hpd0 : Frame.Pending L X (r.own.cta * L.block + r.own.warp * 32) :=
        ⟨hh0t, V5.Progress.not_canceled_of_peer hX hg hne (V5.Progress.cluster_of_sameWarp hsw),
          fun pc' hl => by rw [V5.Progress.exit_get hl] at hg0'; cases hg0'⟩
      have hrel0 : Step.Released L X (r.own.cta * L.block + r.own.warp * 32) := by
        refine ⟨fun _ _ _ _ => Tmem.Pair.ReturnReady.ready hX.tmemPair hg0' ⟨⟨cta, r, hr, 0, ?_⟩,
          fun _ => Tmem.One.covered_of_performed hX ht.mma.tmem1 ⟨cta, r, hr, 0, ?_⟩⟩
          fun _ _ h => (h hlane0).elim⟩ <;>
        simp [Tmem.Pair.WarpRequest.event, hjl]
      refine .inr ⟨X, .thread _, hmax, hpd0, ?_⟩
      rw [V5.Progress.rank_released hrel0, V5.Progress.rank_unreleased hnr]
      omega

/-- **The role facts of the warp steps**, given the warp lag and the lag at an allocation's
result store. -/
theorem collFacts (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Iface.ThreadFacts L X)
    (ha : Iface.AsyncFacts L m X) (hW : WarpLag p L X) (hpub : PublishLag p L X) :
    CollFacts p L m X where
  tcLd := fun hA => tcLd_steps hp hs hmax ht ha hW hA
  tcLdKind := fun hA => tcLdKind_steps hp hA
  allocStore := fun hA => allocStore_steps hmax ht hA
  tmem := fun hpd hnr hw => tmem_blocked_steps hp hs hmax ht hW hpub hpd hnr hw

end
end PTX.Kernels.TmlFa4Fwd.Proof.NextColl

namespace PTX.Kernels.TmlFa4Fwd.Proof.NextColl
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The lag at an allocation's address store -/

private theorem pubI_ofExec {pc : Nat} {e : Event} {o : Option TState} {P : Tmpl → Prop}
    (hu : ∀ f, e ≠ ⟨pc, .ub f⟩) (hP : ∀ m, Fires pc m e o → P m) {x : Exec Tmpl}
    (hx : EventFrame.AllOk (fun m => P m → False) x) (hf : Fires pc (ofExec x) e o) :
    False := by
  cases x with
  | error f => exact hu f hf.1
  | ok m => exact hx (hP m hf)

/-- An allocation event is fired by a `tcgen05.alloc` at its first sub-step. -/
private theorem pubI_alloc_fire {A : List Assumption} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} {grp : CtaGroup} {dst : Option Loc} {n : Nat}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (he : e.kind = .tc (.resource grp dst (.alloc n))) :
    (∃ group base off nc, op = .tcAlloc group base off nc) ∧ t.sub = 0 := by
  have hc := fires_eventClass hf
  rw [he] at hc
  cases op <;> simp only [opEventClass, EventInClass] at hc
  case mem a' =>
    generalize a'.kind = k at hc
    cases k <;> exact hc.elim
  case warp w =>
    generalize w.kind = k at hc
    cases k <;> try (rename_i vm _; cases vm)
    all_goals exact hc.elim
  case fence f => cases f <;> exact hc.elim
  case tcAlloc group base off nc =>
    refine ⟨⟨group, base, off, nc, rfl⟩, ?_⟩
    simp only [eventTmpl, tcTmpl] at hf
    by_contra hs
    refine pubI_ofExec (P := fun m => Fires pc m e o) (fun f h => by rw [h] at he; cases he)
      (fun _ h => h) ?_ hf
    repeat' first
      | trivial
      | (apply EventFrame.allOk_bind; intro _)
      | split
    all_goals (intro hf'; obtain ⟨_, _, rfl, -⟩ := hf'; cases he)
  case tcDealloc | tcRelinquish =>
    exfalso
    simp only [eventTmpl, tcTmpl] at hf
    refine pubI_ofExec (P := fun m => Fires pc m e o) (fun f h => by rw [h] at he; cases he)
      (fun _ h => h) ?_ hf
    repeat' first
      | trivial
      | (apply EventFrame.allOk_bind; intro _)
      | split
    all_goals (intro hf'; simp only [Fires] at hf'; obtain ⟨rfl, -⟩ := hf'; cases he)


/-- Every site of the MMA pipeline machine is after the allocation (pc 1909). -/
private theorem pubI_site_pc (s : Mma.Site) : 1910 ≤ s.pc := by
  cases s <;> simp only [Mma.Site.pc]
  all_goals first
    | omega
    | (rename_i a; cases a <;> simp only <;> omega)
    | (rename_i a; split <;> omega)
    | (rename_i a; fin_cases a <;> decide)
    | (rename_i a b; fin_cases a <;> fin_cases b <;> decide)

/-- Whether an instruction is a `tcgen05.alloc`. -/
@[expose] def isAllocOp : Op → Bool
  | .tcAlloc .. => true
  | _ => false

private theorem pubI_allocCode :
    ((kernel.code.drop 1910).all fun ins => !isAllocOp ins.op) = true := by
  decide +kernel

/-- **The state that makes an allocation** is the MMA startup's allocation site. -/
theorem alloc_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat}
    {σ : (ctl p L g).D} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    σ = .inr ⟨.mma, .inl .alloc⟩ := by
  have hg := Frame.lt_of_get hX he
  have hub : ∀ f, Kind.tc (.resource grp dst (.alloc n)) ≠ .ub f := fun f h => by cases h
  rcases σ with s | ⟨i, d⟩
  · rcases TraceStart.start_kind hp hX hg he hub ⟨s, hσ⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  have hm : Iface.IsMma L g := ht.mma.tmem_ops hg he rfl
  have hi := no_stub hp hX hg hσ
  have hw : warp L g = 12 := hm
  rw [hw] at hi
  subst hi
  rcases d with s | ⟨u, c⟩
  · cases s with
    | set =>
      rcases TraceMma.start_kind' hp hX hσ he hub with ⟨-, _, _, _, h⟩ | ⟨h, -⟩
      · cases h
      · exact (h rfl).elim
    | alloc => rfl
    | wr =>
      obtain ⟨t, ins, o, hat, -, -, hf⟩ := fires hp hX he hub hσ
      have h1 : t.sub = 1 := hat.2.2.1
      have h0 := (pubI_alloc_fire (e := ⟨pc, .tc (.resource grp dst (.alloc n))⟩) hf rfl).2
      omega
    | enter => exact (TraceMma.not_enter (len_of_get he).le hσ).elim
  · obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX he hub hσ
    change kernel.code[c.site.pc]? = some ins at hc
    obtain ⟨⟨group, base, off, nc, hop⟩, -⟩ :=
      pubI_alloc_fire (e := ⟨pc, .tc (.resource grp dst (.alloc n))⟩) hf rfl
    have hmem : ins ∈ kernel.code.drop 1910 := by
      rw [List.mem_iff_getElem?]
      refine ⟨c.site.pc - 1910, ?_⟩
      rw [List.getElem?_drop, Nat.add_sub_cancel' (pubI_site_pc _)]
      exact hc
    have := List.all_eq_true.mp pubI_allocCode ins hmem
    rw [hop] at this
    cases this


/-- The MMA startup's successor of its allocation state: lane 0 stays for the address store
(`.wr`), another lane enters the pipeline machine at its first state. -/
private theorem pubI_next (g : Nat) (e : Event) :
    (ctl p L g).next (.inr ⟨.mma, .inl .alloc⟩) e =
      some (some (if laneOf L g = 0 then .inr ⟨.mma, .inl .wr⟩
        else .inr ⟨.mma, .inr ⟨(), (Mma.code p L g).init⟩⟩)) := by
  unfold ctl
  rw [br_next_inr]
  change ((SiteMachine.branch (Mma.S p L g) (fun _ : Unit => Mma.code p L g)
    Mma.Start.exit).next (.inl .alloc) e).map _ = _
  split <;> rename_i hl <;>
    simp [SiteMachine.branch, Mma.S, hl, SiteMachine.enter, Mma.Start.exit]

/-- **The state after an allocation**: lane 0 stays for the address store (`.wr`), another lane
enters the pipeline machine. -/
theorem after_alloc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) {g k pc : Nat}
    {grp : CtaGroup} {dst : Option Loc} {n : Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    Frame.stateAt (ctl p L) X g (k + 1) = some (some (if laneOf L g = 0 then
      .inr ⟨.mma, .inl .wr⟩ else .inr ⟨.mma, .inr ⟨(), (Mma.code p L g).init⟩⟩)) := by
  obtain ⟨σ, hσ⟩ := followed hp hX htr he fun f h => by cases h
  have := alloc_state hp hX ht hσ he
  subst this
  rw [Frame.stateAt_succ he, hσ]
  exact pubI_next g ⟨pc, .tc (.resource grp dst (.alloc n))⟩

/-- **The lag at an allocation's address store** (`PublishLag`): lane 0, after its allocation, is
at its address store (time `scanBase + 2`), a lane waiting on it at the pipeline's first state
(time `scanBase + 3`). -/
theorem publishLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) : PublishLag p L X := by
  intro g h j pc grp dst n _ _ hg0 _ hh0 hj hhe hge
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hge; simp only at this; omega
  have hsh := after_alloc hp hX ht htr hhe
  have hsg := after_alloc hp hX ht htr hge
  rw [hj] at hsh
  rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega] at hsg
  simp only [hh0, hg0, ↓reduceIte] at hsh hsg
  rw [threadTime_of hsh, threadTime_of hsg]
  simp [time, roleTime, Mm.startT, Mm.time, Mm.endOff, Mma.Site.pipe]

end
end PTX.Kernels.TmlFa4Fwd.Proof.NextColl
