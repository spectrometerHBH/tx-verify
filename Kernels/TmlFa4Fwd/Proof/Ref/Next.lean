-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Time
public import Kernels.TmlFa4Fwd.Proof.Ref.TimeOut
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Kernels.TmlFa4Fwd.Assumptions.WellFormed
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Progress.Shfl
public import Lemmas.V5.Progress.BulkWait
public import Lemmas.V5.Progress.Blocked
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.Exec.Quiet.Base

public section

/-! # What a pending thread does next (`Ref/Next.lean`)

`Iface.ThreadNext L m (Time.timed p L) X g` for a pending thread `g` of a maximal execution of
a safe launch, reduced to the premises `NextPrem` that name what needs a lag of other threads
or a role fact. The case split (`V5.Progress.pending_cases`, after excluding a last
`cp.async.wait_group`, of which the code has none):

* **released**, empty trace: the startup's first shuffle (`NextPrem.start`, a warp collective);
* **released**, machine stopped: it performs its undefined behaviour (`stop_steps`);
* **released**, followed end state `σ`: by local steps it reaches the template of its site
  (`V5.Descent.site_next`). Proved here: undefined behaviour, `bar.sync`, the exit, the proxy and
  initialization fences and the bulk commit. An `mbarrier.try_wait` goes to `ThreadNext`'s poll
  disjunct (`NextPrem.poll`: the object, its poller role, `PollsOn` and the passed barrier 0).
  A warp-collective template (`collTmpl`: shuffles, elections, warp barriers, votes, register
  requests, `tcgen05` operations) steps by the warp's lag (`NextPrem.coll`); every other template
  (reads, writes, arrivals, copies, tensor issues and stores, commits, ...) by `NextPrem.issue`;
* **blocked**: a cluster wait is impossible (no cluster instruction); a `bar.sync` is
  `ThreadNext`'s barrier disjunct; a bulk-group wait steps on the open tensor-store obligation
  (no bulk-group copy exists); register, `tcgen05`, Tensor Memory and `bar.arrive` waits need the
  warp's lag (`NextPrem.reg`, `tc`, `tmem`, `arrive`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

/-- The descent step of thread `g` under `TmlFa4Fwd`'s time table. -/
abbrev StepsAt (p : Params) (L : Launch) (m : Mem0) (X : Execution) (g : Nat) : Prop :=
  V5.Progress.Steps (timed p L) m X (.thread g)

/-- The constraints of `Assumptions.all` survive the quiet in-order extensions. -/
theorem wfQuiet {L : Launch} {m : Mem0} :
    Assumption.WfQuiet (fun pc => Assumptions.commitOrderSites.contains pc) L kernel m
      Assumptions.all :=
  Assumption.WfStep.wfQuiet Assumptions.wfStep

/-! ## Templates -/

/-- The templates this file steps itself (after the poll, which is `ThreadNext`'s). -/
@[expose] def handled : Tmpl → Bool
  | .ub _ | .wait .. | .exit | .fenceProxy .. | .fenceMbarInit _ | .bulkCommit _ => true
  | .bar _ _ _ mode => mode == .sync
  | _ => false

/-- The warp-collective templates: they step with the lanes of the warp. -/
@[expose] def collTmpl : Tmpl → Bool
  | .shfl .. | .elect .. | .warpBar .. | .vote .. | .voteMode .. | .redux .. | .match_ ..
  | .activemask _ | .matrix .. | .setMaxReg .. | .tc .. | .tcLd .. | .tcAllocStore .. => true
  | _ => false

/-- **A pending poller's next poll**: of one of its role's objects, with the object's parity
offset, after its barrier 0 (the premise of `ThreadNext`'s poll disjunct). -/
@[expose] def PollSite (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∃ b : Iface.Mb, b.Poller L g ∧
    PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset ∧
    ∃ j pc cnt, X.get (g, j) = some ⟨pc, .bar Iface.barStart cnt .sync⟩ ∧
      j + 1 < (X.tr g).length

/-- A released pending thread with events whose followed end state `σ` reaches, by local
steps, a concrete state `t1` of `σ` whose template is `tm`. -/
@[expose] def ReleasedAt (p : Params) (L : Launch) (X : Execution) (g : Nat) (tm : Tmpl) :
    Prop :=
  Frame.Pending L X g ∧ Step.Released L X g ∧ X.tr g ≠ [] ∧
    ∃ (σ : (ctl p L g).D) (t t1 : TState),
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) ∧
      Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1 ∧ (ctl p L g).AtD σ t1 ∧
      (ctl p L g).inv σ ∧ out kernel Assumptions.all L g t1 = .ev tm

/-! ## The premises -/

/-- **What the next step of a pending thread needs beyond this file**, for one execution:
the order of the strong pairs (with safety, the conflicts at read bytes are ordered), the role
facts at a poll, and the steps that need the lag of other lanes or a role's event facts. -/
structure NextPrem (p : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- Strong pairs are ordered (`ReadsOrdered.of_safe`). -/
  strong : StrongOrdered L X
  /-- A pending thread without events is at the startup's first shuffle. -/
  start : ∀ {g}, Frame.Pending L X g → X.tr g = [] → StepsAt p L m X g
  /-- At an `mbarrier.try_wait`: the poll is of an object of the thread's role. -/
  poll : ∀ {g mb par acq sc} {k : Bool → TState},
    ReleasedAt p L X g (.wait mb par k acq sc) → PollSite L X g
  /-- At a warp-collective template: the warp's lanes are released or earlier. -/
  coll : ∀ {g tm}, ReleasedAt p L X g tm → collTmpl tm = true → StepsAt p L m X g
  /-- At any other template: the role's event facts (read sources, write and arrival
  shapes, copies, tensor issues and stores, commits, `bar.arrive`). -/
  issue : ∀ {g tm}, ReleasedAt p L X g tm → handled tm = false → collTmpl tm = false →
    StepsAt p L m X g
  /-- A blocked register request: the warp's lanes are earlier or released. -/
  reg : ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g → RegWait L X g → StepsAt p L m X g
  /-- A blocked warp-collective `tcgen05` event. -/
  tc : ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g → TcWait L X g → StepsAt p L m X g
  /-- A blocked paired Tensor Memory operation. -/
  tmem : ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g →
    (TmemOpen L X g ∨ PublishWait L X g) → StepsAt p L m X g
  /-- An unrecorded `bar.arrive`. -/
  arrive : ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g → ArriveWait L X g →
    StepsAt p L m X g

/-! ## Static facts -/

private theorem noAsyncWaitCode :
    kernel.code.all (fun ins => !V5.Cert.Scan.asyncWaitOp ins.op) = true := by
  decide +kernel

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem noAsyncWait (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {pc n : Nat}
    (he : X.get i = some ⟨pc, .asyncWait n⟩) : False :=
  V5.Cert.noAsyncWait_of_scan hX noAsyncWaitCode he

/-! ## Released threads -/

/-- **A released thread at a followed state with events steps or polls.** -/
theorem released_followed (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hN : NextPrem p L m X) {g : Nat}
    (hpd : Frame.Pending L X g) (hrel : Step.Released L X g) (h0 : X.tr g ≠ [])
    {σ : (ctl p L g).D} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) :
    StepsAt p L m X g ∨ PollSite L X g := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  have hub := safe_noUb hsafe
  have hg := hpd.1
  have hsg : SyncGuarded L kernel X :=
    guardedOfTmaSafe hX fun hT => hsafe (.inr (.inr (.inr (.inr (.inr (.inl hT))))))
  have hord : ReadsOrdered L X :=
    ReadsOrdered.of_safe (noMixed_of_safe hsafe) (noRace_of_safe hsafe) hN.strong
  have hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false :=
    fun _ _ _ _ he => noReleasingStore hX he
  have hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false :=
    fun _ _ _ _ _ he => (noAtomicEvent hX he).elim
  have hnf : ∀ e sem s, ¬ X.ThreadFence e sem s := fun _ _ _ => noThreadFence hX
  obtain ⟨t, t1, hrun, hl, hk⟩ :=
    V5.Descent.site_next (C := ctl p L) (fun g hg => ctl_sound hp hg) hX hub hpd hσ
  rcases hk with ⟨f, hout⟩ | ⟨hat, hinv, ins, -, hout⟩
  · exact .inl (V5.Descent.ub_steps_q wfQuiet hX hg h0 hrel hrun hl hout)
  generalize eventTmpl Assumptions.all L g t1 ins.op = tm at hout
  have hR : ReleasedAt p L X g tm := ⟨hpd, hrel, h0, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩
  by_cases hh : handled tm = true
  · cases tm with
    | ub f => exact .inl (V5.Descent.ub_steps_q wfQuiet hX hg h0 hrel hrun hl hout)
    | wait mb par k acq sc => exact .inr (hN.poll hR)
    | exit => exact .inl (V5.Descent.exit_steps_s Assumptions.wfStep hX hg (.inl h0) hrel hrun
        hl ⟨_, hout, rfl, rfl⟩)
    | fenceProxy k sc t' => exact .inl (V5.Descent.quiet_steps_q wfQuiet hX hord hsg hnr hnrmw
        hnf hg (.inl h0) hrel hrun hl hout ⟨rfl, rfl⟩ (.inl ⟨k, sc, rfl⟩))
    | fenceMbarInit t' => exact .inl (V5.Descent.quiet_steps_q wfQuiet hX hord hsg hnr hnrmw
        hnf hg (.inl h0) hrel hrun hl hout ⟨rfl, rfl⟩ (.inr (.inl rfl)))
    | bulkCommit t' => exact .inl (V5.Descent.quiet_steps_q wfQuiet hX hord hsg hnr hnrmw
        hnf hg (.inl h0) hrel hrun hl hout ⟨rfl, rfl⟩ (.inr (.inr (.inr rfl))))
    | bar id t' cnt mode =>
      cases mode with
      | sync => exact .inl (V5.Descent.bar_steps_q wfQuiet hX hg (.inl h0) hrel hrun hl
          ⟨_, hout, rfl, rfl⟩)
      | arrive => simp [handled] at hh
    | _ => simp [handled] at hh
  · have hh' : handled tm = false := by simpa using hh
    by_cases hc : collTmpl tm = true
    · exact .inl (hN.coll hR hc)
    · exact .inl (hN.issue hR hh' (by simpa using hc))

/-! ## Blocked threads -/

/-- **A thread blocked at a bulk-group wait steps** on the open tensor-store obligation. -/
theorem bulk_blocked (hmax : Maximal L kernel Assumptions.all m X) {g : Nat}
    (hnr : ¬ Step.Released L X g) (hb : BulkWait L X g) : StepsAt p L m X g := by
  obtain ⟨pc, mode, n, hw, hnot⟩ := hb
  refine V5.Descent.bulkWait_blocked_steps hmax hw hnot ?_ ?_
  · intro i addr spec hi hn
    refine ⟨.store, fun hall => hn (hall i addr spec hi), ?_⟩
    exact rank_store_lt hnr
  · intro i s hi hb _
    have := (actualCopyShape hmax.1 hi).completion
    rw [this] at hb
    cases hb

/-! ## The classification -/

/-- **What a pending thread of a maximal execution of a safe launch does next** under
`TmlFa4Fwd`'s time table, given `NextPrem` and that the control machine follows every
thread. -/
theorem threadNext_of (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Frame.Tracked (ctl p L) X)
    (hN : NextPrem p L m X) {g : Nat} (hpd : Frame.Pending L X g) :
    Iface.ThreadNext L m (timed p L) X g := by
  have hX := hmax.1
  have hub := safe_noUb (hs.2 X hX)
  have hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩ :=
    fun _ _ h => noAsyncWait hX h
  by_cases hrel : Step.Released L X g
  · by_cases h0 : X.tr g = []
    · exact .inl (hN.start hpd h0)
    rcases hσ : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ
    · exact .inl (stop_steps Assumptions.wfStep hmax hub (timed_sound hp) hpd
        (stateAt_tm_none hσ) hrel)
    · exact (ht g _ hpd.1 hσ).elim
    · rcases released_followed hp hs hmax hN hpd hrel h0 hσ with h | ⟨b, hb, hpoll, hbar⟩
      · exact .inl h
      · exact .inr (.inl ⟨b, hb, hrel, h0, hpoll, hbar⟩)
  · rcases thread_cases hX hpd.1 hna hrel with hw | hw | hw | hw | hw | hw | hw
    · obtain ⟨pc, op, he, -⟩ := hw
      exact (noClusterEvent hX he).elim
    · exact .inl (hN.reg hpd hrel hw)
    · exact .inl (hN.tmem hpd hrel (tmemWait_cases hX hw))
    · obtain ⟨id, cnt, pc, hlen, hbar, -⟩ := hw
      exact .inr (.inr ⟨id, cnt, pc, hrel, hlen, hbar⟩)
    · exact .inl (hN.tc hpd hrel hw)
    · exact .inl (hN.arrive hpd hrel hw)
    · exact .inl (bulk_blocked hmax hrel hw)

/-! ## The poll premise from the roles' poll tables -/

/-- **The role facts at a poll** (each role's state-level `RingFacts.wait`, for the pending
thread's hypothetical next event): at a followed role state at the trace's end, a wait fired
from the site's instruction is an acquire poll of an object of the thread's role with the
parity of its successful polls plus the object's offset. -/
@[expose] def PollTable (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g : Nat} {i : Role} {d : (roleCtl p L g i).D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}, g < L.threads →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (.inr ⟨i, d⟩)) →
    (roleCtl p L g i).AtD d t → (roleCtl p L g i).inv d →
    kernel.code[(roleCtl p L g i).pc d]? = some ins →
    Fires ((roleCtl p L g i).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    ∀ {mb : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope},
      e.kind = .wait mb par ok acq sc → d ≠ (roleCtl p L g i).init ∧ acq = true ∧
      ∃ b : Iface.Mb, b.Poller L g ∧ mb = b.loc L (Iface.cta L g) ∧
        par % 2 = (Iface.polls L X g (X.tr g).length b + b.pollOffset) % 2

/-- **`NextPrem.poll` from the roles' poll tables.** -/
theorem pollSite_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hT : PollTable p L X) {g : Nat} {mb : Loc} {par : Nat} {acq : Bool}
    {sc : MbarScope} {k : Bool → TState} (hR : ReleasedAt p L X g (.wait mb par k acq sc)) :
    PollSite L X g := by
  obtain ⟨hpd, -, -, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ := hR
  have hg := hpd.1
  obtain ⟨ins, hc, hout'⟩ := SiteMachine.site_out (ctl_sound hp hg) hat hinv
  rw [hout] at hout'
  have htm : eventTmpl Assumptions.all L g t1 ins.op = .wait mb par k acq sc := by
    simp only [Out.ev.injEq] at hout'; exact hout'.symm
  have hpc : t1.pc = (ctl p L g).pc σ := (ctl p L g).atD_pc hat
  have hF : ∀ ok, Fires ((ctl p L g).pc σ) (eventTmpl Assumptions.all L g t1 ins.op)
      ⟨(ctl p L g).pc σ, .wait mb par ok acq sc⟩ (some (k ok)) := fun ok => by
    rw [htm]; exact ⟨ok, rfl, rfl⟩
  rcases σ with s | ⟨i, d⟩
  · have hE := Startup.shape hp hat hc (hF true)
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; cases h) | omega
    | elect j => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [exit] at hx
  · obtain ⟨hinit, hacq, b, hb, hm, hpar⟩ := hT hg hσ hat hinv hc (hF true) rfl
    subst hacq hm
    refine ⟨b, hb, ⟨t1.pc, par, ?_, fun t' hrun' ok => ?_⟩, ?_⟩
    · simpa [Iface.polls, Iface.pre] using hpar
    · have ht' : t' = t := Option.some.inj (V5.Core.run_det hrun' hrun)
      subst ht'
      refine ⟨t1, k ok, sc, hl, _, hout, ?_⟩
      rw [hpc]; exact ⟨ok, rfl, rfl⟩
    · obtain ⟨j, hj, pc, hj', hent⟩ := role_bar0 hp hX hub hσ
      refine ⟨j, pc, none, hj', ?_⟩
      rcases Nat.lt_or_ge (j + 1) (X.tr g).length with h | h
      · exact h
      · have hjl : j + 1 = (X.tr g).length := by omega
        rw [hjl, hσ] at hent
        simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          at hent
        exact (hinit hent).elim

/-! ## The poll table from the roles' poll rows -/

private theorem ptWaitCls {c : EventClass} {mb : Loc} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (h : EventInClass c (.wait mb par ok acq sc)) : c = .wait := by
  cases c <;> first | rfl | exact h.elim

private theorem ptMmaStart (s : Mma.Start) :
    (kernel.code[s.pc]?).all (fun ins => opEventClass ins.op != .wait) = true := by
  cases s <;> decide +kernel

private theorem ptNoUb (hub : ¬ HasUb X) {g k : Nat} :
    ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f :=
  fun _ _ _ he f => noUb_get hub he f

/-- **The roles' poll tables** (`PollTable`): at a followed role state at the trace's end, a wait
fired from the site's instruction is an acquire poll of an object of the thread's role (the
roles' state-level poll rows `Trace<Role>.pollAt`), at a state other than the role's first
(whose event is the role's `setmaxnreg`, or the MMA warp's allocation prefix, which polls
nothing). -/
theorem pollTable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) : PollTable p L X := by
  intro g i d t ins e o hg hσ hat hinv hc hf mb par ok acq sc hk
  have hno := ptNoUb hub (X := X) (g := g) (k := (X.tr g).length)
  have hi := no_stub hp hX hg hσ
  cases i with
  | epilogue =>
    have hE := Epilogue.shape hp hat hc hf
    obtain ⟨b, hb, hm, hpar⟩ := TraceEpi.pollAt hp hX hg le_rfl hσ hno hE hk
    have hK := TraceEpi.epiKind hE
    rw [hk] at hK
    simp only [TraceEpi.EpiKind, reduceCtorEq, Kind.wait.injEq, exists_false,
      and_false, or_false, false_or] at hK
    obtain ⟨st, ok', hs, -, -, -, rfl, -⟩ := hK
    refine ⟨fun h => ?_, rfl, b, hb, hm, hpar⟩
    rw [h] at hs; cases hs
  | mma =>
    rcases d with s | ⟨⟨⟩, d⟩
    · have hs := ptMmaStart s
      have hpc : (roleCtl p L g .mma).pc (.inl s) = s.pc := rfl
      rw [hpc] at hc
      rw [hc] at hs
      have := ptWaitCls (hk ▸ fires_eventClass hf)
      simp [this] at hs
    · have hE := Mma.shape hp hat hc hf
      obtain ⟨b, hb, hm, hpar⟩ := TraceMma.pollAt hp hX hg le_rfl hσ hno hE hk
      have hs := TraceMma.ev_wait hE hk
      rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
        simp only [Kind.wait.injEq, reduceCtorEq] at h
      obtain ⟨-, -, -, rfl, -⟩ := h
      refine ⟨fun h => ?_, rfl, b, hb, hm, hpar⟩
      change _ = (Mma.S p L g).enter (fun _ => Mma.code p L g) Mma.Start.exit .set at h
      simp [SiteMachine.enter, Mma.Start.exit] at h
  | softmax =>
    have hE := Softmax.Control.shape hp hg hat hinv.1 hc hf
    obtain ⟨b, hb, hm, hpar⟩ := TraceSoft.pollAt hp hX hg hinv.2 le_rfl hσ hno hE hk
    have hK := TraceSoft.softKind hE (fun f h => by rw [hk] at h; cases h)
    rw [hk] at hK
    simp only [TraceSoft.SoftKind, reduceCtorEq, Kind.wait.injEq, exists_false,
      and_false, or_false, false_or] at hK
    obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := hK
    refine ⟨fun h => ?_, rfl, b, hb, hm, hpar⟩
    subst h
    simp [Softmax.Control.Ev, hk] at hE
  | correction =>
    have hE := Correction.Control.shape hp hat hinv hc hf (fun f h => by rw [hk] at h; cases h)
    obtain ⟨b, hb, hm, hpar⟩ := TraceCorr.pollAt hp hX hg le_rfl hσ hno hE hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨rfl, -, -, -, hs⟩ := TraceCorr.wait_site hE
    refine ⟨fun h => ?_, rfl, b, hb, hm, hpar⟩
    subst h
    rcases hs with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | loader w =>
    have hE := Loader.shape hp hinv hat hc hf
    obtain ⟨b, hb, hm, hpar⟩ := TraceLoader.pollAt hp hX hg le_rfl hno hσ hE hk
    refine ⟨fun h => ?_, ?_, b, hb, hm, hpar⟩
    · subst h
      simp [Loader.Ev, hk] at hE
    · have hwp : Iface.warp L g = Loader.wOf w :=
        TraceLoader.warp_ld (k := (X.tr g).length) ⟨hi.symm, d, hσ⟩
      obtain ⟨j, A, R, t6, hW, hC, hb', -⟩ := TraceLoader.led_le hp hX hg hσ le_rfl hno
      rcases d with ⟨s, v, kk⟩
      have hcl := TraceLoader.cls hp s v kk e j A R t6 hW hC hb' hE
        (by rw [hk]; intros; simp) hwp
      unfold TraceLoader.EvCls at hcl
      rw [hk] at hcl
      rcases hcl with h | ⟨c, par', ok', h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
        ⟨_, h, -⟩
      · simp [TraceLoader.QuietK] at h
      · simp only [Kind.wait.injEq] at h
        exact h.2.2.2.1
      all_goals cases h
  | stub r =>
    exfalso
    have hw : Thread.warp L g < 16 := by
      unfold Thread.warp; rw [hp.block]; omega
    unfold Role.ofWarp at hi
    split_ifs at hi
    omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Next
