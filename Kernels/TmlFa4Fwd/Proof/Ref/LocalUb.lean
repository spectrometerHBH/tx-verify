-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesLoader
public import Kernels.TmlFa4Fwd.Proof.Protocol.TmemOrder
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem
public import Lemmas.Tensor.TensorCopy
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Sync
import Mathlib.Tactic.FinCases
import Lemmas.V5.Cert.ShardLookup
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesCorr

public section

/-! # The thread-machine classes of local safety (`Ref/LocalUb.lean`)

* `NoUb`: `¬ HasUb X` from per-role statements (`RoleNoUb`, `StartNoUb`) under tracking of
  `Thread.ctl` (`V5.Frame.noUb_of_first_stop`), and those from strict steps, safe sites and
  stops (`noUb_strict`);
* `Soft`: the softmax lanes' stop clause (`roleStop_soft`: a softmax step stops only at the
  exit);
* `Unalloc`: `¬ Unalloc m X`, every touched byte allocated, given the global input reads
  (`GlobalReads`);
* `Aligned`: the `setmaxnreg`, CTA-barrier and `tcgen05` classes of ERR-ALIGNED-MISMATCH (the
  barrier pcs `BarPcs` and the `tcgen05` collectives `TcSched` open);
* `GReads`: `GlobalReads` from the roles' scan schedules (the loaders' reads open). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- No event of a lane of role `r` at a followed role state is undefined behaviour, and a role
step that stops is the lane's exit. -/
@[expose] def RoleNoUb (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ k (d : (Thread.roleCtl p L g r).D) e,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨r, d⟩)) →
    (∀ f, e.kind ≠ .ub f) ∧ ((Thread.roleCtl p L g r).next d e = none → e.kind = .exit)

/-- No event at a followed startup state is undefined behaviour. -/
@[expose] def StartNoUb (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, ∀ k (s : Startup.D) e, X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)) → ∀ f, e.kind ≠ .ub f

/-- A followed startup state stops only at an undefined-behaviour event: its sites other than
the dispatch (never followed, `Thread.inl_exit`) step on every event of their shape. -/
theorem start_stop (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {s : Startup.D} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    (hn : (Startup.code p L g).next s e = none) : False := by
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  have hE := Thread.start_ev hp hX he hub hσ
  obtain ⟨site, x1, x2, x3⟩ := s
  obtain ⟨pc, kd⟩ := e
  change Startup.succ L g _ _ = none at hn
  cases site with
  | sh j =>
    fin_cases j <;> simp only [Startup.Ev] at hE <;> obtain ⟨_, _, hk⟩ := hE <;>
      subst hk <;> simp [Startup.succ, Startup.word32] at hn <;>
      split at hn <;> simp at hn
  | elect j =>
    simp only [Startup.Ev] at hE
    rcases hE with ⟨_, _, -, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [Startup.succ] at hn
    · exact hub f hk
  | init n => simp only [Startup.succ] at hn; split at hn <;> simp at hn
  | fence => simp [Startup.succ] at hn
  | bar => simp [Startup.succ] at hn
  | enter r => simp [Thread.exit] at hx


/-! ## Strict steps

The control machine is `.deferred`: its step obligations (`Ref/*V5.lean` `stepAt`) reach a
successor state only up to undefined behaviour on the way (`SiteMachine.Good`), so a followed
state's event may be the undefined behaviour of the crossing into it. `CtlStrict` states that the
steps of the followed states are strict (`SiteMachine.StepFor`); under it every event at a
followed state, undefined behaviour included, is its site instruction's (`fired_strict`). -/

/-- Every step between followed states of the control machine is strict. -/
@[expose] def CtlStrict (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, ∀ j (dj : (Thread.ctl p L g).D) ej σ, X.get (g, j) = some ej →
    V5.Frame.stateAt (Thread.ctl p L) X g j = some (some dj) →
    (Thread.ctl p L g).next dj ej = some (some σ) → (Thread.ctl p L g).StepFor dj ej

/-- **Under strict steps an event at a followed state is its site instruction's event**,
undefined behaviour included. -/
theorem fired_strict (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hs : CtlStrict p L X) {g k : Nat} {e : Event} {σ : (Thread.ctl p L g).D}
    (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some σ)) :
    ∃ t o ins, (Thread.ctl p L g).AtD σ t ∧ (Thread.ctl p L g).inv σ ∧
      kernel.code[(Thread.ctl p L g).pc σ]? = some ins ∧
      Fires ((Thread.ctl p L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o := by
  have hg := V5.Frame.lt_of_get hX he
  refine V5.Frame.strict_site (Thread.ctlSound hp) hX he hσ ?_ ?_
  · intro _
    obtain ⟨t, ht, ha, -⟩ := Startup.start_atD (g := g) hp
    exact ⟨t, ht, ha, by simp [SiteMachine.enter, Thread.exit]⟩
  · intro j dj ej _ hej hd hn
    exact hs g hg j dj ej _ hej hd hn

/-- A statement of every warp's role, from the six roles'. -/
private theorem of_roles (hp : Pre p L m) {P : Role → Prop} (hsoft : P .softmax)
    (hcorr : P .correction) (hmma : P .mma) (hepi : P .epilogue) (hld : ∀ b, P (.loader b)) :
    ∀ g < L.threads, P (Role.ofWarp (Thread.warp L g)) := by
  intro g _
  unfold Role.ofWarp
  split_ifs
  · exact hsoft
  · exact hcorr
  · exact hmma
  · exact hepi
  · exact hld false
  · exact hld true
  · exfalso
    have hb := hp.block
    have : g % L.block < 512 := hb ▸ Nat.mod_lt g (by rw [hb]; decide)
    unfold Thread.warp at *
    omega

/-- **No undefined behaviour**, from the startup's and the six roles' statements. -/
theorem noUb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hstart : StartNoUb p L X)
    (hsoft : RoleNoUb p L X .softmax) (hcorr : RoleNoUb p L X .correction)
    (hmma : RoleNoUb p L X .mma) (hepi : RoleNoUb p L X .epilogue)
    (hld : ∀ b, RoleNoUb p L X (.loader b)) : ¬ HasUb X := by
  have hrole := of_roles (P := RoleNoUb p L X) hp hsoft hcorr hmma hepi hld
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hg := V5.Frame.lt_of_get hX he
  have safe : ∀ i d v, X.get (g, i) = some v →
      V5.Frame.stateAt (Thread.ctl p L) X g i = some (some d) → ∀ f, v.kind ≠ .ub f := by
    intro i d v hv hd
    rcases d with s | ⟨r, d⟩
    · exact hstart g hg i s v hv hd
    · have hr := Thread.no_stub hp hX hg hd
      subst hr
      exact (hrole g hg g hg rfl i d v hv hd).1
  refine V5.Frame.noUb_of_first_stop (C := Thread.ctl p L) hX safe ?_ he f rfl
  intro i d v hv hd _ hn
  have hn' := V5.Frame.next_none_of_stop hv hd hn (htr g (i + 1) hg)
  have hub := safe i d v hv hd
  rcases d with s | ⟨r, d⟩
  · exfalso
    have h0 : (Startup.code p L g).next s v = none := by
      rw [Thread.br_next_inl] at hn'
      simpa using hn'
    exact start_stop hp hX hv hub hd h0
  · have hr := Thread.no_stub hp hX hg hd
    subst hr
    refine (hrole g hg g hg rfl i d v hv hd).2 ?_
    rw [Thread.br_next_inr] at hn'
    simpa using hn'

/-! ## The per-role obligations under strict steps

`noUb_strict` splits each role's statement into three: its steps between followed states are
strict (`RoleSafe.strict`), its site instructions fire no undefined behaviour from a concrete
state of the site (`RoleSafe.site`), and it stops only at the exit (`RoleSafe.stop`). The startup's
steps are strict (`startStrict`, `Startup.stepFor`) and its sites fire no undefined behaviour once
the shared base is the first shuffled word (`startNoUb`, `Startup.site_noUb`, `Thread.words`); the
output warp's steps are strict (`roleStrict_epi`, `Epilogue.stepFor`). -/

/-- The startup's steps are strict at every state that is not a dispatch. -/
@[expose] def StartStrict (p : Params) (L : Launch) : Prop :=
  ∀ g < L.threads, ∀ (s : Startup.D) e, Thread.exit L g s = none →
    (Startup.code p L g).StepFor s e

/-- The steps of role `r` out of its followed states are strict. -/
@[expose] def RoleStrict (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ j (d : (Thread.roleCtl p L g r).D) e d',
    X.get (g, j) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨r, d⟩)) →
    (Thread.roleCtl p L g r).next d e = some (some d') → (Thread.roleCtl p L g r).StepFor d e

/-- No site of role `r` fires undefined behaviour from a concrete state of a followed state. -/
@[expose] def RoleSite (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r →
    ∀ k (d : (Thread.roleCtl p L g r).D) e t o ins,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨r, d⟩)) →
    (Thread.roleCtl p L g r).AtD d t → (Thread.roleCtl p L g r).inv d →
    kernel.code[(Thread.roleCtl p L g r).pc d]? = some ins →
    Fires ((Thread.roleCtl p L g r).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    ∀ f, e.kind ≠ .ub f

/-- Role `r` stops following a lane only at its exit, on an event that is no undefined
behaviour. -/
@[expose] def RoleStop (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ k (d : (Thread.roleCtl p L g r).D) e,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨r, d⟩)) →
    (∀ f, e.kind ≠ .ub f) → (Thread.roleCtl p L g r).next d e = none → e.kind = .exit

/-- The three obligations of a role. -/
structure RoleSafe (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop where
  strict : RoleStrict p L X r
  site : RoleSite p L X r
  stop : RoleStop p L X r

private theorem exit_none {L : Launch} {g : Nat} {s : Startup.D} (hx : Thread.exit L g s = none) :
    ∀ r, s.site ≠ .enter r := by
  intro r hr
  simp [Thread.exit, hr] at hx

/-- **The startup's steps are strict.** -/
theorem startStrict (hp : Pre p L m) : StartStrict p L := fun _ _ _ e hx =>
  Startup.stepFor hp (exit_none hx) e

/-- **No event at a followed startup state is undefined behaviour**: the steps into it are the
startup's, strict, so the event is its site's, from a concrete state of the site. -/
theorem startNoUb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    StartNoUb p L X := by
  intro g hg k s e he hσ f
  have hstart : ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (Thread.ctl p L g).AtD (Thread.ctl p L g).init t ∧
      (Thread.ctl p L g).inv (Thread.ctl p L g).init := by
    obtain ⟨t, ht, ha, -⟩ := Startup.start_atD (g := g) hp
    exact ⟨t, ht, ha, by simp [SiteMachine.enter, Thread.exit]⟩
  have hS := startStrict hp
  obtain ⟨t, o, ins, hat, hi, hc, hf⟩ := V5.Frame.strict_site (Thread.ctlSound hp) hX he hσ
    (fun _ => hstart) (fun j dj ej _ _ _ hn => by
      rcases dj with s0 | ⟨r, d⟩
      · exact SiteMachine.branch_inl_stepFor (fun hx => hS g hg s0 ej hx)
          (Thread.ctl_handoff hp hg)
      · exact (Thread.br_next_inr_inl hn).elim)
  exact Startup.site_noUb hp hat (exit_none hi.2) (Thread.words hp hX hg hσ).1 hc hf f

/-- **The output warp's steps are strict.** -/
theorem roleStrict_epi (hp : Pre p L m) : RoleStrict p L X .epilogue := by
  intro g hg _ _ d e _ _ _ _
  have h : (Epilogue.code p L g).StepFor d e := fun {_ _} => Epilogue.stepFor hp hg d e
  exact @h

/-- **The control machine's steps between followed states are strict**, from the roles'. -/
theorem ctlStrict_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hr : ∀ g < L.threads, RoleStrict p L X (Role.ofWarp (Thread.warp L g))) :
    CtlStrict p L X := by
  intro g hg j dj ej σ hej hd hn
  rcases dj with s | ⟨r, d⟩
  · have hS := startStrict hp
    have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.roleCtl p L g)
        (Thread.exit L g)).StepFor (.inl s) ej :=
      SiteMachine.branch_inl_stepFor (fun hx => hS g hg s ej hx) (Thread.ctl_handoff hp hg)
    exact @h2
  · have hrw := Thread.no_stub hp hX hg hd
    subst hrw
    rw [Thread.br_next_inr] at hn
    rcases hm : (Thread.roleCtl p L g (Role.ofWarp (Thread.warp L g))).next d ej with
      _ | _ | d'
    · rw [hm] at hn; cases hn
    · rw [hm] at hn; cases hn
    · have h : (Thread.roleCtl p L g _).StepFor d ej := fun {_ _} =>
        hr g hg g hg rfl j d ej d' hej hd hm
      have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.roleCtl p L g)
          (Thread.exit L g)).StepFor (.inr ⟨_, d⟩) ej := SiteMachine.branch_inr_stepFor h
      exact @h2

/-- A role's statement of `noUb`, under strict steps. -/
theorem roleNoUb_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hs : CtlStrict p L X) {r : Role} (hsite : RoleSite p L X r) (hstop : RoleStop p L X r) :
    RoleNoUb p L X r := by
  intro g hg hw k d e he hσ
  obtain ⟨t, o, ins, hat, hi, hc, hf⟩ := fired_strict hp hX hs he hσ
  have hub := hsite g hg hw k d e t o ins he hσ hat hi hc hf
  exact ⟨hub, hstop g hg hw k d e he hσ hub⟩

/-- **No undefined behaviour**, from the six roles' obligations (`RoleSafe`). -/
theorem noUb_strict (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X)
    (hsoft : RoleSafe p L X .softmax) (hcorr : RoleSafe p L X .correction)
    (hmma : RoleSafe p L X .mma) (hepi : RoleSafe p L X .epilogue)
    (hld : ∀ b, RoleSafe p L X (.loader b)) : ¬ HasUb X := by
  have hs : CtlStrict p L X := ctlStrict_of hp hX
    (of_roles (P := RoleStrict p L X) hp hsoft.strict hcorr.strict hmma.strict hepi.strict
      fun b => (hld b).strict)
  have h (r : Role) (h : RoleSafe p L X r) : RoleNoUb p L X r := roleNoUb_of hp hX hs h.site h.stop
  exact noUb hp hX htr (startNoUb hp hX) (h _ hsoft) (h _ hcorr) (h _ hmma) (h _ hepi)
    fun b => h _ (hld b)

/-! ### Role-local strictness

`fired_strict` needs strict steps of the one thread it is applied to, so a role's statement
follows from its own strictness (`roleNoUb_strict`), and `noUb_mixed` takes the softmax and
correction lanes' statements directly (their control machines skip local float runs whose
operands the control state does not fix, so `RoleStrict` is not available for them; their
statements come from the data machines). -/

/-- The steps of thread `g` between followed states of the control machine are strict. -/
@[expose] def CtlStrictG (p : Params) (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∀ j (dj : (Thread.ctl p L g).D) ej σ, X.get (g, j) = some ej →
    V5.Frame.stateAt (Thread.ctl p L) X g j = some (some dj) →
    (Thread.ctl p L g).next dj ej = some (some σ) → (Thread.ctl p L g).StepFor dj ej

/-- **Under strict steps of thread `g` an event at a followed state is its site instruction's
event**, undefined behaviour included. -/
theorem fired_strictG (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hs : CtlStrictG p L X g) {k : Nat} {e : Event} {σ : (Thread.ctl p L g).D}
    (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some σ)) :
    ∃ t o ins, (Thread.ctl p L g).AtD σ t ∧ (Thread.ctl p L g).inv σ ∧
      kernel.code[(Thread.ctl p L g).pc σ]? = some ins ∧
      Fires ((Thread.ctl p L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o := by
  refine V5.Frame.strict_site (Thread.ctlSound hp) hX he hσ ?_ ?_
  · intro _
    obtain ⟨t, ht, ha, -⟩ := Startup.start_atD (g := g) hp
    exact ⟨t, ht, ha, by simp [SiteMachine.enter, Thread.exit]⟩
  · intro j dj ej _ hej hd hn
    exact hs j dj ej _ hej hd hn

/-- The steps of a lane are strict when its role's are. -/
theorem ctlStrictG_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hr : RoleStrict p L X (Role.ofWarp (Thread.warp L g))) :
    CtlStrictG p L X g := by
  intro j dj ej σ hej hd hn
  rcases dj with s | ⟨r, d⟩
  · have hS := startStrict hp
    have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.roleCtl p L g)
        (Thread.exit L g)).StepFor (.inl s) ej :=
      SiteMachine.branch_inl_stepFor (fun hx => hS g hg s ej hx) (Thread.ctl_handoff hp hg)
    exact @h2
  · have hrw := Thread.no_stub hp hX hg hd
    subst hrw
    rw [Thread.br_next_inr] at hn
    rcases hm : (Thread.roleCtl p L g (Role.ofWarp (Thread.warp L g))).next d ej with
      _ | _ | d'
    · rw [hm] at hn; cases hn
    · rw [hm] at hn; cases hn
    · have h : (Thread.roleCtl p L g _).StepFor d ej := fun {_ _} =>
        hr g hg rfl j d ej d' hej hd hm
      have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.roleCtl p L g)
          (Thread.exit L g)).StepFor (.inr ⟨_, d⟩) ej := SiteMachine.branch_inr_stepFor h
      exact @h2

/-- **A role's statement of `noUb` from its own obligations** (`RoleSafe`). -/
theorem roleNoUb_safe (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {r : Role} (h : RoleSafe p L X r) : RoleNoUb p L X r := by
  intro g hg hw k d e he hσ
  have hs : CtlStrictG p L X g := ctlStrictG_of hp hX hg (by rw [hw]; exact h.strict)
  obtain ⟨t, o, ins, hat, hi, hc, hf⟩ := fired_strictG hp hX hs he hσ
  subst hw
  have hub := h.site g hg rfl k d e t o ins he hσ hat hi hc hf
  exact ⟨hub, h.stop g hg rfl k d e he hσ hub⟩

/-- **No undefined behaviour**, from the softmax and correction lanes' statements and the other
roles' obligations. -/
theorem noUb_mixed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X)
    (hsoft : RoleNoUb p L X .softmax) (hcorr : RoleNoUb p L X .correction)
    (hmma : RoleSafe p L X .mma) (hepi : RoleSafe p L X .epilogue)
    (hld : ∀ b, RoleSafe p L X (.loader b)) : ¬ HasUb X :=
  noUb hp hX htr (startNoUb hp hX) hsoft hcorr (roleNoUb_safe hp hX hmma)
    (roleNoUb_safe hp hX hepi) fun b => roleNoUb_safe hp hX (hld b)


/-! ## The MMA warp's, the output warp's and the loaders' obligations (area `ldmma`)

* `roleStrict_mma`, `roleStrict_ld`: their steps are strict (`Mma.stepFor_M`, `Loader.stepFor`);
* `roleSafe_ld` (`roleSite_ld`, `roleStop_ld`): the loader lanes' obligations, from the open
  premises `LdCpSrc`, `LdPgBase` (sites) and `LdReads`, `LdDiv` (stops);
* `roleSafe_epi` (`roleSite_epi`, `roleStop_epi`): the output warp's obligations, from its scan
  schedule;
* `roleSafe_mma` (`roleSite_mma`, `roleStop_mma`): the MMA warp's obligations, from its scan
  schedule and the allocation word it reads back (`MmaAllocWord`). -/

section LdMma

/-- **The MMA warp's steps are strict** (`Mma.stepFor_M`). -/
theorem roleStrict_mma (hp : Pre p L m) : RoleStrict p L X .mma := by
  intro g hg _ _ d e _ _ _ _
  have h : (Mma.M p L g).StepFor d e := fun {_ _} => Mma.stepFor_M hp hg d e
  exact @h

/-- **The loaders' steps are strict** (`Loader.stepFor`). -/
theorem roleStrict_ld (hp : Pre p L m) (b : Bool) : RoleStrict p L X (.loader b) := by
  intro g hg _ _ d e _ _ _ _
  have h : (Loader.F p L g b).StepFor d e := fun {_ _} => Loader.stepFor hp hg d e
  exact @h

/-- **Open premise (the loaders' reads)**: the bytes of every read of a loader lane at a followed
state rebuild (the scheduler's and request words, the page-table words, the lane's local
re-reads of its own stores). -/
@[expose] def LdReads (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ b, ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
    ∀ k (d : Loader.D) pc a bs, X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    ∃ v, rebuild 3 bs = .ok v

/-- **Open premise (the loaders' divisions)**: at the first pass's `tiles` site the chosen
request's coordinate divisions are defined for the tile count the lane receives. -/
@[expose] def LdDiv (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ b, ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
    ∀ k (d : Loader.D) pc md a b' c x ok,
    X.get (g, k) = some ⟨pc, .shfl md a b' c (.bits 32 x) ok⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    d.site = .tiles false → Loader.afterTiles p L g d x ≠ none

/-- The loader step stops only at the exit, for an event of the site's shape whose read bytes
rebuild and whose tile count has defined divisions. -/
private theorem ld_succ_none {g w : Nat} {d : Loader.D} {e : Event}
    (hev : Loader.Ev p L g w d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hrd : ∀ a bs, e.kind = .rd a bs → ∃ v, rebuild 3 bs = .ok v)
    (hdv : d.site = .tiles false → ∀ x, (∃ md a b c ok, e.kind = .shfl md a b c (.bits 32 x) ok) →
      Loader.afterTiles p L g d x ≠ none)
    (hn : Loader.succ p L g w d e = none) : e.kind = .exit := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub hrd ⊢
  rcases d with ⟨site, v, k⟩
  simp only at hdv
  have hu : (∃ f, kd = Kind.ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site <;> (try cases ‹Epilogue.Scan›) <;>
    simp only [Loader.Ev, hu, or_false] at hev
  all_goals (cases kd <;> simp only [reduceCtorEq, exists_false, false_and, and_false] at hev ⊢)
  all_goals (try obtain ⟨_, hv⟩ := hrd _ _ rfl)
  all_goals (try simp_all [Loader.succ, Loader.word32, Loader.toExit])
  all_goals (repeat' split at hn) <;> simp_all

/-- **The loader lanes stop only at their exit** (`RoleStop`), from the open premises `LdReads`
and `LdDiv`. -/
theorem roleStop_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hr : LdReads p L X) (hdv : LdDiv p L X) (b : Bool) : RoleStop p L X (.loader b) := by
  intro g hg hw k d e he hσ hub hn
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev : Loader.Ev p L g (Loader.wOf b) d e := Loader.shape hp hi hat hc hf
  refine ld_succ_none hev hub (fun a bs h => ?_) (fun hs x ⟨md, a, b', c, ok, hk⟩ => ?_) hn
  · obtain ⟨pc, kd⟩ := e
    simp only at h
    subst h
    exact hr b g hg hw k d pc a bs he hσ
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    exact hdv b g hg hw k d pc md a b' c x ok he hσ hs


/-! ### The output warp's sites and stops

At a followed output-warp state the lane holds the scheduler's reference values
(`TraceScan.inv`, from the schedule `S` and the launch words `hI`, `Local.inputWords`). So its
reads are of 4-byte aligned words of `cu_q` (`Epilogue.read_rd`), its tensor stores are of the
chosen request's tile (`TraceEpi.write_tile`, `Epilogue.store_noUb`), its other sites fire no
undefined behaviour (`Epilogue.Ev`), and it stops only at its exit: the reads rebuild, and the
first pass's tile count divisions have rules (`TraceScan.chosen_spec`). -/

private theorem epi_cta (hp : Pre p L m) {g : Nat} (hg : g < L.threads) :
    g / L.block < L.grid := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  exact (Nat.div_lt_iff_lt_mul hb).mpr (by unfold Launch.threads at hg; exact hg)

/-- A site of the output warp other than a read or a store makes no undefined behaviour. -/
private theorem ev_noUb {g : Nat} {d : Epilogue.D} {e : Event} (hev : Epilogue.Ev p L g d e)
    (hrd : ∀ k, d.site ≠ .word k) (hq0 : d.site ≠ .q0) (hq1 : d.site ≠ .q1)
    (hst : ∀ st b, d.site ≠ .store st b) : ∀ f, e.kind ≠ .ub f := by
  intro f hk
  cases hs : d.site <;> simp only [Epilogue.Ev, hs, hk] at hev
  case word k => exact hrd k hs
  case q0 => exact hq0 hs
  case q1 => exact hq1 hs
  case store st b => exact hst st b hs
  all_goals simp at hev

/-- **No site of the output warp fires undefined behaviour** under the schedule `S`. -/
theorem roleSite_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : TraceScan.InputWords p X) {S : TraceSched.CollSched L}
    (hS : TraceScan.EpiSched p L S) (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    RoleSite p L X .epilogue := by
  intro g hg hw k d e t o ins he hσ hat _ hc hf
  change Epilogue.D at d
  change Epilogue.AtD p L g d t at hat
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ _ o at hf
  have hk : k < (X.tr g).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  have hF := TraceScan.inv hp hX hI hS hg hw k d hk.le hσ hk (hrb g hg k)
  have hal4 : p.cuQBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.1
  have hrd : ∀ (h : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1),
      (Epilogue.rdAddr p L g d).toNat % 4 = 0 → ∀ f, e.kind ≠ .ub f := by
    intro h hal f hk
    obtain ⟨bs, hb⟩ := Epilogue.read_rd hat hc hf h hal
    rw [hb] at hk; cases hk
  cases hs : d.site with
  | word k' =>
    refine hrd (.inl ⟨k', hs⟩) ?_
    simp only [TraceScan.Fits, hs] at hF
    obtain ⟨r, n0, v0, -, hR, -, -, hL, hrd'⟩ := hF
    rw [TraceScan.rdAddr_eq hp hs hR hL hrd']
    omega
  | q0 | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, TraceScan.ChosenVals p (g / L.block) R bal d
        (TraceScan.shc X g k) (TraceScan.vtc X g k) := by
      simp only [TraceScan.Fits, hs] at hF
      first | exact hF | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    first
      | (refine hrd (.inr (.inl hs)) ?_
         simp only [Epilogue.rdAddr, hs, hi]
         rw [TraceScan.addrS_toNat0 hp (by omega)]
         omega)
      | (refine hrd (.inr (.inr hs)) ?_
         simp only [Epilogue.rdAddr, hs, hi]
         rw [TraceScan.addrS_toNat4 hp hib]
         omega)
  | store st b =>
    have hw13 : Iface.IsEpi L g := TraceScan.warp_epi hw
    simp only [TraceScan.Fits, hs] at hF
    obtain ⟨R, bal, ⟨hC, -, -⟩, -, -⟩ := hF
    obtain ⟨b0, hW, -⟩ := TraceScan.chosen_spec hp (epi_cta hp hg) rfl hC
    have hT := Thread.tileMap_eq (epi_cta hp hg) hW
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      TraceEpi.write_tile hp hX hI hS hg hw13 hσ hk (hrb g hg k) ⟨st, b, hs⟩ hT
    exact Epilogue.store_noUb hp hat hc hf hs h1 h2 h3 h4 h5 h6 h7
      (hp.qOffset_le_total (by omega))
  | _ =>
    refine ev_noUb (Epilogue.shape hp hat hc hf) ?_ ?_ ?_ ?_ <;> simp [hs]

/-- The first pass's tile count step does not stop on the reference tile count: the scan ended
at a group of the batch, so it picked a request of the batch (`TraceScan.picked_of_pre`), whose
coordinate divisions have rules (`TraceScan.chosen_spec`). -/
private theorem tiles_ne (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Epilogue.D}
    {ns nv : Nat} {e : Event} (hs : d.site = .tiles false) (hF : TraceScan.Fits p L g d ns nv)
    (hE : TraceScan.Expect p L g d ns e) (hev : Epilogue.Ev p L g d e) :
    Epilogue.succ p L g d e ≠ none := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  simp only at hs
  subst hs
  obtain ⟨R, n0, v0, hP, hEV, -, -, -, hB, hpv⟩ := hF
  obtain ⟨hEnd, htot, hgx, hcur, hgxB⟩ := hEV
  have hPk := TraceScan.picked_of_pre hp (epi_cta hp hg) ⟨hEnd, hB, hgxB⟩
  have hpv' := hpv rfl
  simp only at htot hgx hcur hpv'
  subst htot hgx hcur hpv'
  obtain ⟨pc, kind⟩ := e
  simp only [Epilogue.Ev] at hev
  obtain ⟨recv, ok, hk⟩ := hev
  subst hk
  simp only [TraceScan.Expect] at hE
  have hx := hE R n0 v0 hP hEnd
  subst hx
  obtain ⟨-, -, -, -, -, h1, h2⟩ := TraceScan.chosen_spec hp (epi_cta hp hg) rfl
    (d := ⟨.tiles false, w, dn, tl, u1, u2, u4, u8, u16, TraceScan.T p false R, grp, acc,
      TraceScan.gxv p (g / L.block) false R, TraceScan.curv p (g / L.block) false R, bal,
      TraceScan.pvv p false R bal, TraceScan.ntv p false R bal, c0, c1⟩)
    ⟨hPk, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro hn
  simp only [Epilogue.succ, Epilogue.afterTiles] at hn
  simp only [TraceScan.ntv] at h1 h2
  simp only [h1, h2, ↓reduceIte] at hn
  simp at hn

/-- The output warp's step stops only at the exit on an event of its site's shape that is no
undefined behaviour and returns what the reference says. -/
private theorem succ_none (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Epilogue.D}
    {ns nv : Nat} {e : Event} (hF : TraceScan.Fits p L g d ns nv)
    (hE : TraceScan.Expect p L g d ns e) (hev : Epilogue.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) (hn : Epilogue.succ p L g d e = none) : e.kind = .exit := by
  by_cases ht : d.site = .tiles false
  · exact absurd hn (tiles_ne hp hg ht hF hE hev)
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  obtain ⟨pc, kind⟩ := e
  simp only at ht hub ⊢
  cases s
  case exit l => simpa [Epilogue.Ev] using hev
  case word k =>
    simp only [Epilogue.Ev] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    · subst hk
      obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hF
      simp only [TraceScan.Expect] at hE
      simp only [Epilogue.succ, hE r n0 v0 hP hR hns] at hn
      simp [Epilogue.word32] at hn
    · exact absurd hk (hub f)
  case q0 | q1 =>
    all_goals simp only [Epilogue.Ev] at hev
    all_goals rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    all_goals try exact absurd hk (hub f)
    all_goals subst hk
    all_goals simp only [TraceScan.Expect] at hE
    all_goals simp only [Epilogue.succ, hE] at hn
    all_goals simp [Epilogue.word32] at hn
  case tiles l =>
    cases l
    · exact absurd rfl ht
    · simp only [Epilogue.Ev] at hev
      obtain ⟨_, _, hk⟩ := hev
      subst hk
      simp [Epilogue.succ] at hn
      repeat' split at hn
      all_goals simp at hn
  case commit st | free st => fin_cases st <;> simp [Epilogue.succ] at hn
  case store st b => simp [Epilogue.succ] at hn
  case drain st => simp [Epilogue.succ] at hn
  case start => simp [Epilogue.succ] at hn
  all_goals simp only [Epilogue.Ev] at hev
  all_goals first
    | (obtain ⟨_, h⟩ := hev; subst h)
    | (obtain ⟨_, _, h⟩ := hev; subst h)
  all_goals (simp [Epilogue.succ, Epilogue.word32] at hn; try (repeat' split at hn) <;> simp_all)

/-- **The output warp stops only at its exit** under the schedule `S`. -/
theorem roleStop_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : TraceScan.InputWords p X) {S : TraceSched.CollSched L}
    (hS : TraceScan.EpiSched p L S) (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    RoleStop p L X .epilogue := by
  intro g hg hw k d e he hσ hub hn
  change Epilogue.D at d
  change Epilogue.succ p L g d e = none at hn
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev : Epilogue.Ev p L g d e := Epilogue.shape hp hat hc hf
  have hk : k < (X.tr g).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  have hF := TraceScan.inv hp hX hI hS hg hw k d hk.le hσ hk (hrb g hg k)
  have hE := TraceScan.expect hp hI hS hg hw he hF (TraceScan.colls_eq X g k) hev
    (fun _ => hrb g hg (k + 1))
  exact succ_none hp hg hF hE hev hub hn

/-- **The output warp's three obligations** under the schedule `S`. -/
theorem roleSafe_epi (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : TraceScan.InputWords p X) {S : TraceSched.CollSched L}
    (hS : TraceScan.EpiSched p L S) (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    RoleSafe p L X .epilogue :=
  ⟨roleStrict_epi hp, roleSite_epi hp hX hI hS hrb, roleStop_epi hp hX hI hS hrb⟩

/-! ## The MMA warp's site and stop obligations (`roleSite_mma`, `roleStop_mma`) -/

/-- **The MMA warp's allocation word** (the premise of `roleSite_mma`/`roleStop_mma`): a read of
its CTA's allocation word by a lane of the MMA warp after the lane's allocation returns a 32-bit
word. It holds by the Tensor Memory protocol (`mmaAllocWord`, `Protocol.word_read`: the read
returns lane 0's stored column). -/
@[expose] def MmaAllocWord (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .mma → ∀ k pc ra bs,
    X.get (g, k) = some ⟨pc, .rd ra bs⟩ → ra.loc = Iface.wordLoc L (Iface.cta L g) →
    ra.size = 4 → TraceMma.AllocAt L X g k → ∃ x, rebuild 3 bs = .ok (.bits 32 x)

/-- **`MmaAllocWord` from the thread facts and the Tensor Memory protocol**: the read-back of
the allocation word after the allocation returns column 0 (`Protocol.word_read`). -/
theorem mmaAllocWord (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (hq : Protocol.TmemProto L X) : MmaAllocWord L X := by
  intro g hg _ k pc ra bs he hloc hsz hal
  obtain ⟨j, hj, pcj, hje, -⟩ := hal
  have hb := Protocol.word_read hp hX ht (Protocol.tmemFacts ht) hq hg hj hje he hloc hsz
  subst hb
  exact ⟨_, TraceMma.rebuild_colBytes 0⟩

open TraceScan TraceSched Arith32 in
/-- **The first pass's divisions are defined** at a `tiles` state of the output warp's scheduler
holding the scan's reference values, for the tile count the reference says it receives
(`pick_vals`, `coords_W`, as `Soft.softDiv`). -/
theorem epi_afterTiles_ne (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {D : Epilogue.D}
    {ns nv pc : Nat} {md : ShflMode} {a : Value} {b c : Nat} {x : BitVec 64} {ok : Bool}
    (hF : Fits p L g D ns nv) (hE : Expect p L g D ns ⟨pc, .shfl md a b c (.bits 32 x) ok⟩)
    (hs : D.site = .tiles false) : Epilogue.afterTiles p L g D x ≠ none := by
  simp only [Fits, hs] at hF
  obtain ⟨R, n0, v0, hP, ⟨hEnd, htot, hgx, hcur, hge⟩, -, -, -, hB, hpv⟩ := hF
  simp only [Expect, hs] at hE
  have hx := hE R n0 v0 hP hEnd
  simp only [Value.bits.injEq, true_and] at hx
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨n, hW, -, hntv, hitem, -⟩ := pick_vals hp hc ⟨hEnd, hB, hge⟩
  have hr : sub32 (Epilogue.ctaW L g) (add32 (sub32 D.cur (mul32 D.tot (Epilogue.headsW p)))
      D.pv) = W (g / L.block - tilePrefix p n * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv trivial]
  obtain ⟨hco, h1, h2⟩ := coords_W (d := { D with nt := x }) hp (coord_of_work hp hW) hr
    (by rw [hx]; exact hntv)
  have h1' : divOk (Epilogue.coords p L g { D with nt := x }).n1
      (Epilogue.coords p L g { D with nt := x }).d1 = true := by rw [hco]; exact h1
  have h2' : divOk (Epilogue.coords p L g { D with nt := x }).n2
      (Epilogue.coords p L g { D with nt := x }).d2 = true := by rw [hco]; exact h2
  simp only [Epilogue.afterTiles, h1', h2', ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]

open TraceScan TraceSched TraceScanMma in
/-- **The MMA warp's reads return words**: a scheduler or request read at a followed state of
the pipeline machine rebuilds to a 32-bit word (the scan's reference, `mexpect`, and the used-K
word, `uk_read`). -/
theorem mma_read_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {d : Mma.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    ∃ y, rebuild 3 bs = .ok (.bits 32 y) := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, -, -⟩ := hP hk (hrb g hg k)
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  have hev : Mma.Ev p L g d _ := Mma.shape hp hat hc hf
  rcases hs with ⟨k', hs⟩ | hs | hs | hs
  · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hoff : off p L g d = offL p L g d.site.late := by
      simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
      (fun h => by simp [isColl] at h)
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF'
    obtain ⟨r', n0, v0, hP', hR', hns', -⟩ := hF'
    simp only [Expect, pi_site, hs, piS] at hE
    exact ⟨_, hE r' n0 v0 hP' hR' hns'⟩
  · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hoff : off p L g d = offL p L g d.site.late := by
      simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
      (fun h => by simp [isColl] at h)
    simp only [Expect, pi_site, hs, piS] at hE
    exact ⟨_, hE⟩
  · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hoff : off p L g d = offL p L g d.site.late := by
      simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
      (fun h => by simp [isColl] at h)
    simp only [Expect, pi_site, hs, piS] at hE
    exact ⟨_, hE⟩
  · obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    exact ⟨_, uk_read hp hU hF' hs he hev⟩

open TraceScan TraceSched TraceScanMma in
/-- **The MMA warp's first-pass divisions are defined**: at its `tiles false` state the lane
holds the scan's reference values and receives the reference tile count, so the divisions are
the output warp's (`pi_afterTiles`, `epi_afterTiles_ne`). -/
theorem mma_tiles_ne (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {d : Mma.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {pc : Nat} {md : ShflMode} {a : Value} {b c : Nat} {x : BitVec 64} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c (.bits 32 x) ok⟩)
    (hs : d.site = .tiles false) : Mma.afterTiles p L g d x ≠ none := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, -, -⟩ := hP hk (hrb g hg k)
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  have hev : Mma.Ev p L g d _ := Mma.shape hp hat hc hf
  obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
  have hoff : off p L g d = offL p L g d.site.late := by
    simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
  have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
    (fun _ => hrb g hg (k + 1))
  have hps : (pi d).site = .tiles false := by simp [hs, piS]
  have hne := epi_afterTiles_ne hp hg hF' hE hps
  intro h0
  apply hne
  rw [← pi_afterTiles, h0]
  rfl

open TraceScan TraceSched in
/-- **The MMA warp stops only at its exit** (`RoleStop`): its startup part never rests at its
hand-off (`TraceMma.not_enter`); its pipeline machine's steps on an event of the site's shape
(`Mma.shape`) stop only on a read that does not rebuild (excluded by `mma_read_word` and the
allocation word, `MmaAllocWord`) or at undefined first-pass divisions (excluded by
`mma_tiles_ne`). -/
theorem roleStop_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : TraceScan.InputWords p X) (hU : TraceScanMma.UsedKWords p X)
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hw : MmaAllocWord L X) : RoleStop p L X .mma := by
  intro g hg hr k d e he hσ hub hn
  have hk := (List.getElem?_eq_some_iff.mp he).1
  rcases d with s | ⟨u, d⟩
  · change ((Mma.S p L g).next s e).map _ = none at hn
    cases s
    all_goals first | (simp at hn; done) | exact (TraceMma.not_enter hk.le hσ).elim
  · cases u
    change (Mma.succ p L g d e).map _ = none at hn
    have hs0 : Mma.succ p L g d e = none := by simpa using hn
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev : Mma.Ev p L g d e := Mma.shape hp hat hc hf
    obtain ⟨pc, kd⟩ := e
    obtain ⟨site, v⟩ := d
    cases site
    case ldAlloc =>
      obtain ⟨ra, bs, hk', hloc, hsz⟩ := TraceMma.ldAlloc_event hp hat hc hf rfl
      simp only at hk'
      subst hk'
      obtain ⟨-, -, hal, -⟩ :=
        TraceMma.hist hp hX hg k _ hk.le hσ (TraceMma.noUb_of_get hX he)
      obtain ⟨y, hy⟩ := hw g hg hr k pc ra bs he hloc hsz hal
      simp [Mma.succ, hy] at hs0
    case word k' | q0 | q1 | uk =>
      all_goals simp only [Mma.Ev] at hev
      all_goals rcases hev with ⟨bs, hk'⟩ | ⟨f, hk'⟩
      all_goals try exact absurd hk' (hub f)
      all_goals subst hk'
      first
        | obtain ⟨y, hy⟩ := mma_read_word hp hX hI hU hS hrb hg hr hσ he (.inl ⟨_, rfl⟩)
        | obtain ⟨y, hy⟩ := mma_read_word hp hX hI hU hS hrb hg hr hσ he (.inr (.inl rfl))
        | obtain ⟨y, hy⟩ := mma_read_word hp hX hI hU hS hrb hg hr hσ he (.inr (.inr (.inl rfl)))
        | obtain ⟨y, hy⟩ := mma_read_word hp hX hI hU hS hrb hg hr hσ he (.inr (.inr (.inr rfl)))
      simp [Mma.succ, hy, Mma.word32] at hs0
    case tiles l =>
      simp only [Mma.Ev] at hev
      obtain ⟨recv, ok, hk'⟩ := hev
      subst hk'
      cases l
      · cases recv with
        | bits w x =>
          by_cases hw32 : w = 32
          · subst hw32
            have hne := mma_tiles_ne hp hX hI hU hS hrb hg hr hσ he rfl
            simp only [Mma.succ, ↓reduceIte, Bool.false_eq_true] at hs0
            cases hx : Mma.afterTiles p L g ⟨.tiles false, v⟩ x with
            | none => exact absurd hx hne
            | some a => simp [hx] at hs0
          · simp [Mma.succ, hw32] at hs0
        | _ => simp [Mma.succ] at hs0
      · simp [Mma.succ] at hs0
        split at hs0 <;> simp at hs0
    case exit l => simpa [Mma.Ev] using hev
    all_goals simp only [Mma.Ev] at hev
    all_goals shape_destructR hev
    all_goals first
      | exact (hub _ rfl).elim
      | (simp [Mma.succ, Mma.word32] at hs0; done)
      | (simp [Mma.succ, Mma.word32] at hs0
         repeat' split at hs0
         all_goals simp_all)

open TraceScan TraceSched in
/-- **No site of the MMA warp fires undefined behaviour** (`RoleSite`): the startup part's
events are exact (`TraceMma.start_event`); the pipeline machine's sites fire their shapes
(`Mma.shape`), its reads, polls, commits and elections are aligned (`Mma.site_noUb_al`), its MMAs
issue the words of its reference invariant (`TraceScanMma.inv`, `TraceMma.qk_words`/`pv_words`,
`TraceMma.qk_event`/`pv_event`), and its deallocation frees the word it read from the allocation
word (`TraceMma.hist`, `MmaAllocWord`, `Mma.dealloc_noUb`). -/
theorem roleSite_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : TraceScanMma.UsedKWords p X)
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hw : MmaAllocWord L X) : RoleSite p L X .mma := by
  intro g hg hr k d e t o ins he hσ hat hinv hc hf
  have hk := (List.getElem?_eq_some_iff.mp he).1
  rcases d with s | ⟨u, d⟩
  · rcases TraceMma.start_event hp hat hc hf hinv.2 with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ <;>
      subst h <;> intro f h' <;> cases h'
  · cases u
    obtain ⟨site, v⟩ := d
    cases site
    case ldAlloc =>
      obtain ⟨ra, bs, hk', -, -⟩ := TraceMma.ldAlloc_event hp hat hc hf rfl
      intro f h
      rw [hk'] at h
      cases h
    case word k' => exact Mma.site_noUb_al hp hg hat hc hf (.inl ⟨k', rfl⟩)
    case q0 => exact Mma.site_noUb_al hp hg hat hc hf (.inr (.inl rfl))
    case q1 => exact Mma.site_noUb_al hp hg hat hc hf (.inr (.inr (.inl rfl)))
    case uk => exact Mma.site_noUb_al hp hg hat hc hf (.inr (.inr (.inr (.inl rfl))))
    case wt k' =>
      exact Mma.site_noUb_al hp hg hat hc hf (.inr (.inr (.inr (.inr (.inl ⟨k', rfl⟩)))))
    case mw b ld =>
      exact Mma.site_noUb_al hp hg hat hc hf
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ld, rfl⟩))))))
    case cm c =>
      exact Mma.site_noUb_al hp hg hat hc hf
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, rfl⟩)))))))
    case eq b =>
      exact Mma.site_noUb_al hp hg hat hc hf
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl⟩))))))))
    case ep b =>
      exact Mma.site_noUb_al hp hg hat hc hf
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, rfl⟩)))))))))
    case ce c =>
      exact Mma.site_noUb_al hp hg hat hc hf
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, rfl⟩)))))))))
    case relinq l =>
      have h := TraceMma.relinq_event (d := ⟨.relinq l, v⟩) hp hc hf rfl
      intro f h'
      rw [h] at h'
      cases h'
    case dealloc l =>
      obtain ⟨-, -, -, hrd⟩ := TraceMma.hist hp hX hg k _ hk.le hσ (TraceMma.noUb_of_get hX he)
      obtain ⟨r, -, pc, ra, bs, hget, hloc, hsz, hreb, hal⟩ := hrd (by simp) (by simp)
      obtain ⟨x, hx⟩ := hw g hg hr r pc ra bs hget hloc hsz hal
      rw [hx] at hreb
      exact Mma.dealloc_noUb hp hat hc hf rfl ⟨x, (Except.ok.inj hreb).symm⟩
    case qk b j =>
      obtain ⟨k0, -, hP⟩ := TraceScanMma.inv hp hX hI hU hS hg hr k _ hk.le hσ
      obtain ⟨-, hJ, -⟩ := hP hk (hrb g hg k)
      obtain ⟨r, w, -, hacc, hst, hqd⟩ := TraceMma.qk_words hp hJ rfl
      obtain ⟨pc, rfl⟩ := TraceMma.qk_event hp hg hat hc hf rfl (Nat.mod_lt _ (by decide)) hacc
        hst hqd
      intro f h
      cases h
    case pv b j =>
      obtain ⟨k0, -, hP⟩ := TraceScanMma.inv hp hX hI hU hS hg hr k _ hk.le hσ
      obtain ⟨-, hJ, -⟩ := hP hk (hrb g hg k)
      obtain ⟨r, w, -, hacc, ha, hb, -⟩ := TraceMma.pv_words hJ (.inr (.inl ⟨j, rfl⟩))
      obtain ⟨pc, rfl⟩ := TraceMma.pv_event hp hg hat hc hf rfl (Nat.mod_lt _ (by decide)) hacc
        ha hb
      intro f h
      cases h
    all_goals
      have hev := Mma.shape hp hat hc hf
      intro f hk'
      obtain ⟨pc, kd⟩ := e
      simp only at hk'
      subst hk'
      simp [Mma.Ev] at hev

open TraceScan TraceSched in
/-- **The MMA warp's three obligations** (`RoleSafe`), from its scan schedule and the allocation
word it reads back. -/
theorem roleSafe_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : TraceScanMma.UsedKWords p X)
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hw : MmaAllocWord L X) : RoleSafe p L X .mma :=
  ⟨roleStrict_mma hp, roleSite_mma hp hX hI hU hS hrb hw, roleStop_mma hp hX hI hU hS hrb hw⟩

/-- **Open premise (the loaders' row-copy sources)**: at a followed loader state at a row copy,
the copy's global source address (the row's pair of words, plus the lane's column, plus 0 or
128) is a multiple of 16. -/
@[expose] def LdCpSrc (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ b, ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
    ∀ k (d : Loader.D) e, X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    ∀ per half i c, d.site = .cp per half i c →
      (Arith32.add64 (d.v.x0 ||| d.v.x1 <<< 32) (ValuesLoader.cpCol L g per half) +
        BitVec.ofInt 64 (Loader.cpOff c)).toNat % 16 = 0

/-- **Open premise (the loaders' first page-table row)**: at a followed loader state at a
page-table load of the first period, the row base `rd11` is 4-aligned. -/
@[expose] def LdPgBase (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ b, ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
    ∀ k (d : Loader.D) e, X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    ∀ it, d.site = .pgLd .prime it → d.v.su.rd11.toNat % 4 = 0

/-- **No site of a loader lane fires undefined behaviour** (`RoleSite`), from the open premises
`LdCpSrc` and `LdPgBase` (`ValuesLoader.site_noUb`). -/
theorem roleSite_ld (hp : Pre p L m) (hcp : LdCpSrc p L X) (hpg : LdPgBase p L X) (b : Bool) :
    RoleSite p L X (.loader b) := by
  intro g hg hw k d e t o ins he hσ hat hinv hc hf
  change Loader.D at d
  change Loader.AtD p L g (Loader.wOf b) d t at hat
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ _ o at hf
  exact ValuesLoader.site_noUb hp hg hat hinv hc hf
    (fun per half i c hs => hcp b g hg hw k d e he hσ per half i c hs)
    (fun it hs => hpg b g hg hw k d e he hσ it hs)
    (fun _ _ hs => ValuesLoader.tc_pol hat hs)

/-- **The loader lanes' three obligations** (`RoleSafe`), from the open premises `LdCpSrc`,
`LdPgBase`, `LdReads` and `LdDiv`. -/
theorem roleSafe_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hcp : LdCpSrc p L X) (hpg : LdPgBase p L X) (hr : LdReads p L X) (hdv : LdDiv p L X)
    (b : Bool) : RoleSafe p L X (.loader b) :=
  ⟨roleStrict_ld hp b, roleSite_ld hp hcp hpg b, roleStop_ld hp hX hr hdv b⟩

end LdMma

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Soft
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Open premise 1**: no event of a softmax lane at a followed softmax control state is
undefined behaviour. -/
@[expose] def SoftSafe (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
    ∀ k (d : Softmax.Control.D) e, X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    ∀ f, e.kind ≠ .ub f

/-- **Open premise 2**: the bytes of every read of a softmax lane at a followed softmax control
state rebuild to a value (they are initialized). -/
@[expose] def SoftReads (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
    ∀ k (d : Softmax.Control.D) pc a bs, X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    ∃ v, rebuild 3 bs = .ok v

/-- The softmax control step stops only at the exit, for an event of the site's shape whose
read bytes rebuild. -/
private theorem succ_none {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hrd : ∀ a bs, e.kind = .rd a bs → ∃ v, rebuild 3 bs = .ok v)
    (hdv : d.site = .tiles false → ∀ x, (∃ md a b c ok, e.kind = .shfl md a b c (.bits 32 x) ok) →
      Softmax.Control.afterTiles p L g d x ≠ none)
    (hn : Softmax.Control.succ p L g d e = none) : e.kind = .exit := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub hrd ⊢
  rcases d with ⟨site, v, k, acc⟩
  simp only at hdv
  have hu : (∃ f, kd = Kind.ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site <;>
    simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, hu, or_false] at hev
  all_goals (try split_ifs at hev)
  all_goals first
    | subst hev
    | (obtain ⟨_, h⟩ := hev; subst h)
    | (obtain ⟨_, _, h⟩ := hev; subst h)
    | (obtain ⟨_, _, _, h⟩ := hev; subst h)
  all_goals (try obtain ⟨_, hv⟩ := hrd _ _ rfl)
  all_goals (try simp_all [Softmax.Control.succ, Softmax.Control.word32])
  all_goals (repeat' split at hn) <;> simp_all

/-- **Open premise 3**: at the first pass's `tiles` site the chosen request's divisions are
defined for the tile count the lane receives (`Softmax.Control.afterTiles` does not stop): its
divisors are the tile count and the heads per group, nonzero for a CTA of the launch. -/
@[expose] def SoftDiv (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
    ∀ k (d : Softmax.Control.D) pc md a b c x ok,
    X.get (g, k) = some ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    d.site = .tiles false → Softmax.Control.afterTiles p L g d x ≠ none

open TraceScan TraceSched Arith32 in
/-- **The first pass's divisions are defined** (`SoftDiv`): at the `tiles` site the lane holds
the scan's reference values (`TraceSoft.fits_at`) and receives the chosen request's tile count
(`TraceSoft.sexpect`), so the divisors are those of the CTA's work item (`pick_vals`,
`coords_W`). -/
theorem softDiv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : SoftDiv p L X := by
  intro g hg hw k d pc md a b c x ok he hσ hs
  have hub : ∀ f, Kind.shfl md a b c (.bits 32 x) ok ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, -, hev⟩ := TraceSoft.fits_at hp hX hI hS hg hw hσ (hrb g hg k) he hub
  have hE := TraceSoft.sexpect hp hI hS hg hw he hF (colls_eq X g k) hev
    (fun _ => hrb g hg (k + 1))
  have hsE : (TraceSoft.toE d).site = .tiles false := by
    simp only [TraceSoft.toE, TraceSoft.siteE, hs]
  simp only [Fits, hsE] at hF
  obtain ⟨R, n0, v0, hP, ⟨hEnd, htot, hgx, hcur, hge⟩, -, -, -, hB, hpv⟩ := hF
  simp only [Expect, hsE] at hE
  have hx := hE R n0 v0 hP hEnd
  simp only [Value.bits.injEq, true_and] at hx
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨n, hW, -, hntv, hitem, -⟩ := pick_vals hp hc ⟨hEnd, hB, hge⟩
  have hr : sub32 (Epilogue.ctaW L g) (add32 (sub32 (TraceSoft.toE d).cur
      (mul32 (TraceSoft.toE d).tot (Epilogue.headsW p))) (TraceSoft.toE d).pv) =
      W (g / L.block - tilePrefix p n * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv trivial]
  obtain ⟨hco, h1, h2⟩ := coords_W (d := { TraceSoft.toE d with nt := x }) hp
    (coord_of_work hp hW) hr (by rw [hx]; exact hntv)
  have e1 : (Softmax.coords p L g { d.v.sc with nt := x }).n1 =
      (Epilogue.coords p L g { TraceSoft.toE d with nt := x }).n1 := rfl
  have e2 : (Softmax.coords p L g { d.v.sc with nt := x }).d1 =
      (Epilogue.coords p L g { TraceSoft.toE d with nt := x }).d1 := rfl
  have e3 : (Softmax.coords p L g { d.v.sc with nt := x }).n2 =
      (Epilogue.coords p L g { TraceSoft.toE d with nt := x }).n2 := rfl
  have e4 : (Softmax.coords p L g { d.v.sc with nt := x }).d2 =
      (Epilogue.coords p L g { TraceSoft.toE d with nt := x }).d2 := rfl
  have h1' : divOk (Softmax.coords p L g { d.v.sc with nt := x }).n1
      (Softmax.coords p L g { d.v.sc with nt := x }).d1 = true := by
    rw [e1, e2, hco]; exact h1
  have h2' : divOk (Softmax.coords p L g { d.v.sc with nt := x }).n2
      (Softmax.coords p L g { d.v.sc with nt := x }).d2 = true := by
    rw [e3, e4, hco]; exact h2
  simp only [Softmax.Control.afterTiles, h1', h2', ↓reduceIte, ne_eq, reduceCtorEq,
    not_false_eq_true]

/-- **The softmax lanes stop only at their exit** (`NoUb.RoleStop`), from the open premises
`SoftReads` and `SoftDiv`. -/
theorem roleStop_soft (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hr : SoftReads p L X) (hdv : SoftDiv p L X) : NoUb.RoleStop p L X .softmax := by
  intro g hg hw k d e he hσ hub hn
  obtain ⟨hev, -⟩ := TraceSoft.ev_at hp hX hg he hub hσ
  refine succ_none hev hub (fun a bs h => ?_) (fun hs x ⟨md, a, b, c, ok, hk⟩ => ?_) hn
  · obtain ⟨pc, kd⟩ := e
    simp only at h
    subst h
    exact hr g hg hw k d pc a bs he hσ
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    exact hdv g hg hw k d pc md a b c x ok he hσ hs

/-- **The softmax lanes make no undefined behaviour and stop only at their exit**, from the open
premises `SoftSafe`, `SoftReads` and `SoftDiv`. -/
theorem roleNoUb_soft (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hs : SoftSafe p L X) (hr : SoftReads p L X) (hdv : SoftDiv p L X) :
    NoUb.RoleNoUb p L X .softmax := fun g hg hw k d e he hσ =>
  have hub := hs g hg hw k d e he hσ
  ⟨hub, roleStop_soft hp hX hr hdv g hg hw k d e he hσ hub⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Soft

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Unalloc
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem cta_lt (hp : Pre p L m) {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have hb := hp.block
  have hth : g < L.grid * L.block := hg
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

/-- A byte of a shared location with a window offset is allocated. -/
private theorem win1 (hp : Pre p L m) {c : Nat} (hc : c < L.grid) {l : Loc}
    (h1 : l.space = .shared) (h2 : l.cta = c) (h3 : L.sharedBase ≤ l.addr)
    (h4 : l.addr < L.sharedBase + 232448) : m l ≠ none := by
  obtain ⟨sp, ct, ad⟩ := l
  simp only at h1 h2 h3 h4
  subst h1 h2
  have h := hp.shared.2.2 ct hc (ad - L.sharedBase) (by omega)
  rwa [show L.sharedBase + (ad - L.sharedBase) = ad by omega] at h

/-- A byte covered by an access inside a launched CTA's shared window is allocated. -/
private theorem win (hp : Pre p L m) {c : Nat} (hc : c < L.grid) {a : Acc} {l : Loc}
    (h1 : a.loc.space = .shared) (h2 : a.loc.cta = c) (h3 : L.sharedBase ≤ a.loc.addr)
    (h4 : a.loc.addr + a.size ≤ L.sharedBase + 232448) (hcov : a.Covers l) : m l ≠ none := by
  obtain ⟨c1, c2, c3, c4⟩ := hcov
  exact win1 hp hc (c1 ▸ h1) (c2 ▸ h2) (by omega) (by omega)

/-- A byte in a region of the Iface layout is allocated. -/
private theorem sh_contains (hp : Pre p L m) {c : Nat} (hc : c < L.grid) {r : Sh} {l : Loc}
    (h : Sh.Contains L c r l) : m l ≠ none := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : r.base + r.size ≤ 232448 := by cases r <;> simp only [Sh.base, Sh.size] <;> omega
  refine win1 hp hc h1 h2 ?_ ?_ <;> rcases h3 with ⟨h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega

/-- The 8 bytes of an object of a launched CTA are allocated. -/
private theorem mbar_alloc (hp : Pre p L m) {c : Nat} (hc : c < L.grid) (b : Mb) {l : Loc}
    (hcov : Acc.Covers { loc := b.loc L c, size := 8 } l) : m l ≠ none := by
  have hsb := hp.shared
  have hb : b.off + 8 ≤ 400 := by
    cases b <;> simp only [Mb.off] <;> (try split) <;> omega
  refine win hp hc ?_ ?_ ?_ ?_ hcov <;> simp only [Mb.loc, Tm.bar] <;> omega

/-- The words of the ordinary shared accesses lie in the window. -/
private theorem rd_sh_alloc (hp : Pre p L m) (hmem : MemEvents p L X) {g k pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hg : g < L.threads) (he : At X g k ⟨pc, .rd a bs⟩)
    (hs : a.loc.space = .shared) {l : Loc} (hcov : a.Covers l) : m l ≠ none := by
  have hc := cta_lt hp hg
  have hsb := hp.shared
  have hr : row L g < 128 := Nat.mod_lt _ (by decide)
  rcases hmem.rd_sh hg he hs with ⟨hw, h1, h2, h3, h4, h5⟩ | ⟨-, h1, st, hst, n, hn, hl⟩ |
      ⟨-, h1, hl⟩
  · have : softStage L g ≤ 1 := by
      simp only [IsSoft, softStage] at hw ⊢; omega
    exact win hp hc h2 h3 (by omega) (by omega) hcov
  · refine win hp hc (by rw [hl]; rfl) (by rw [hl]; rfl) ?_ ?_ hcov <;>
      simp only [hl, h1, statLoc] <;> omega
  · refine win hp hc (by rw [hl]; rfl) (by rw [hl]; rfl) ?_ ?_ hcov <;>
      simp only [hl, h1, wordLoc] <;> omega

private theorem wr_sh_alloc (hp : Pre p L m) (hmem : MemEvents p L X) {g k pc : Nat} {a : Acc}
    {bs : List Byte} (hg : g < L.threads) (he : At X g k ⟨pc, .wr a bs⟩)
    (hs : a.loc.space = .shared) {l : Loc} (hcov : a.Covers l) : m l ≠ none := by
  have hc := cta_lt hp hg
  have hsb := hp.shared
  have hr : row L g < 128 := Nat.mod_lt _ (by decide)
  rcases hmem.wr_sh hg he hs with ⟨hw, h1, n, hn, hl⟩ | ⟨-, st, h1, q, hq, w, hw, hl⟩ |
      ⟨-, h1, hl⟩
  · have : softStage L g ≤ 1 := by
      simp only [IsSoft, softStage] at hw ⊢; omega
    refine win hp hc (by rw [hl]; rfl) (by rw [hl]; rfl) ?_ ?_ hcov <;>
      simp only [hl, h1, statLoc] <;> omega
  · have := st.isLt
    refine win hp hc (by rw [hl]) (by rw [hl]; rfl) ?_ ?_ hcov <;> simp only [hl, h1] <;> omega
  · refine win hp hc (by rw [hl]; rfl) (by rw [hl]; rfl) ?_ ?_ hcov <;>
      simp only [hl, h1, wordLoc] <;> omega

/-- A named object of an event is one of its CTA's objects. -/
private theorem named_alloc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) {i : EvId} {e : Event} {o : Loc} (he : X.get i = some e)
    (hn : namedMbar e.kind = some o) {l : Loc}
    (hcov : Acc.Covers { loc := o, size := 8 } l) : m l ≠ none := by
  obtain ⟨g, k⟩ := i
  have hg := Frame.lt_of_get hX he
  obtain ⟨b, rfl⟩ := ht.ring.own hg he hn
  exact mbar_alloc hp (cta_lt hp hg) b hcov

/-- **Every mbarrier operand is allocated.** -/
private theorem uses_alloc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) {i : EvId} {o : Loc} (hu : X.UsesMbar i o) {l : Loc}
    (hcov : Acc.Covers { loc := o, size := 8 } l) : m l ≠ none := by
  rcases hu with ⟨tx, c, r, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hcm⟩ | ⟨ni, pc, he⟩ |
      ⟨s, r, ⟨pc, he⟩, htg⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ | ⟨a, s, ⟨pc, he⟩, hm⟩ |
      ⟨s, tg, c, hci, -, -⟩ | ⟨c, pc, he⟩
  · exact named_alloc hp hX ht he rfl hcov
  · obtain ⟨g, k⟩ := i
    rw [ht.ring.copy_group (Frame.lt_of_get hX he) he rfl] at hcm
    cases hcm
  · exact named_alloc hp hX ht he rfl hcov
  · obtain ⟨g, k⟩ := i
    obtain ⟨b, -, -, hall⟩ := ht.ring.commit (Frame.lt_of_get hX he) he rfl
    rw [hall r o htg] at hcov
    exact named_alloc hp hX ht he rfl hcov
  · exact named_alloc hp hX ht he rfl hcov
  · obtain ⟨g, k⟩ := i
    exact (ht.ring.no_inval (Frame.lt_of_get hX he) he rfl).elim
  · subst hm
    exact named_alloc hp hX ht he rfl hcov
  · exact (noClcIssue hX hci).elim
  · exact named_alloc hp hX ht he rfl hcov

private theorem idx_lt {s : TcMma.OperandSpec} {op : TcMma.Operand} {idx : Nat} {l : Loc}
    (hd : s.descriptor = Tm.qkDsc ∨ s.descriptor = Tm.pvDsc)
    (h : s.byteLoc op idx = some l) : idx < 4096 := by
  by_contra hx
  unfold TcMma.OperandSpec.byteLoc at h
  rcases hd with hd | hd <;> rw [hd] at h <;> cases op <;>
    simp [Tm.qkDsc, Tm.pvDsc, TcMma.Operand.extent, TcMma.Kind.k, TcMma.Kind.width] at h
    <;> omega

/-- **The MMA operand bytes are allocated** (the Q stages and the K/V slots). -/
private theorem mma_alloc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) {op : TcMma.Operand} {idx : Nat}
    {l : Loc} (h : s.byteLoc op idx = some l) : m l ≠ none := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := id hi
  have hg := Frame.lt_of_get hX he
  have hc := cta_lt hp hg
  have hsb := hp.shared
  have hw := ht.mma.mma_role hg he rfl
  obtain ⟨st, hst, u, j, hq | hq⟩ := ht.mma.mma hg hw he rfl
  · have hd := (Protocol.qk_spec_eq hq hi).2.2.2
    have hx := idx_lt (by rw [hd]; exact .inl rfl) h
    obtain ⟨⟨o1, h1, e1⟩, o2, h2, e2⟩ := Protocol.qk_bytes hp hq hi hx
    have h3 : 2 * u % 3 < 3 := Nat.mod_lt _ (by decide)
    cases op
    · rw [e1] at h; cases h
      exact win1 hp hc rfl rfl (by simp only; omega) (by simp only; omega)
    · rw [e2] at h; cases h
      exact win1 hp hc rfl rfl (by simp only; omega) (by simp only; omega)
  · have hd := (Protocol.pv_spec_eq hq hi).2.2.2
    have hx := idx_lt (by rw [hd]; exact .inr rfl) h
    obtain ⟨e1, o2, h2, e2⟩ := Protocol.pv_bytes hp hq hi hx
    have h3 : (2 * u + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    cases op
    · rw [e1] at h; cases h
    · rw [e2] at h; cases h
      exact win1 hp hc rfl rfl (by simp only; omega) (by simp only; omega)

private theorem noNcLoads' (pc : Nat) : Assumptions.all.any (·.ncLoads pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    Assumptions.inputReadOnly, Assumptions.idealArith, Assumptions.approx, Assumptions.lg2,
    Assumptions.bf16Convert, Assumptions.swExp2, Assumptions.pollAgree,
    Assumptions.commitOrder, Assumptions.tcLdDataflow, Assumptions.delayedTmem,
    Assumption.segmentExact, Assumption.pollAgreeAt, Assumption.commitOrderAt,
    Assumption.tcLdDataflowAt]

private theorem covers_one {a : Acc} {l : Loc} (hs : a.size = 1) (h : a.Covers l) : l = a.loc := by
  obtain ⟨c1, c2, c3, c4⟩ := h
  obtain ⟨sp, ct, ad⟩ := l
  obtain ⟨⟨sp', ct', ad'⟩, sz⟩ := a
  simp only at c1 c2 c3 c4 hs ⊢
  subst c1 c2 hs
  congr 1
  omega

/-- The open premise on global reads: every byte an ordinary read outside shared and local
memory covers is allocated (the scheduler, used-K and page-table words of the input arrays; their
addresses follow the roles' scheduler scans, `Ref/TraceScan*`). -/
@[expose] def GlobalReads (m : Mem0) (X : Execution) : Prop :=
  ∀ {i pc a bs}, X.get i = some ⟨pc, .rd a bs⟩ → a.loc.space ≠ .shared → a.loc.space ≠ .local →
    ∀ l, a.Covers l → m l ≠ none

/-- Every byte a local access covers is allocated (`localBytes`: the loader lanes' page-row
tables, `Loader.Ev`'s `lacc` sites, inside the lane's 128 local bytes). -/
@[expose] def LocalBytes (m : Mem0) (X : Execution) : Prop :=
  ∀ {i a w}, X.Access i a w → a.loc.space = .local → ∀ l, a.Covers l → m l ≠ none

/-- A byte of a 16-byte K or V cache row segment is allocated. -/
private theorem kv_alloc (hp : Pre p L m) {lay : CacheLayout} {page h r d : Nat} {a : Acc}
    {l : Loc} (hl : lay = p.kLayout ∨ lay = p.vLayout) (hpg : page < p.pages)
    (hh : h < p.kvHeads) (hr : r < 16) (hd : d < 128) (hd8 : d % 8 = 0) (hz : a.size = 16)
    (hloc : a.loc = lay.loc page h r d) (hcov : a.Covers l) : m l ≠ none := by
  obtain ⟨c1, c2, c3, c4⟩ := hcov
  obtain ⟨sp, ct, ad⟩ := l
  simp only at c1 c2 c3 c4
  rw [hloc] at c1 c2 c3 c4
  simp only [CacheLayout.loc, globalLoc] at c1 c2 c3 c4
  subst c1 c2
  rw [hz] at c4
  have hy := Nat.sub_lt_left_of_lt_add c3 c4
  generalize hY : ad - (lay.base + 2 * (page * lay.pageStride + h * lay.headStride +
    r * lay.rowStride + d)) = y at hy
  have hd' : d + y / 2 < 128 := by omega
  have key : ∀ x : ℝ, HasValue m (lay.loc page h r (d + y / 2)) (.float .bf16 x) →
      m ⟨.global, 0, ad⟩ ≠ none := by
    intro x hv
    have := hv (y % 2) (by change y % 2 < 2; omega)
    have he : (lay.loc page h r (d + y / 2)).at (y % 2) = ⟨.global, 0, ad⟩ := by
      simp only [CacheLayout.loc, globalLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
    rw [he] at this
    rw [this]; simp
  obtain ⟨h1, h2⟩ := hp.kvBytes page hpg h hh r hr (d + y / 2) hd'
  rcases hl with rfl | rfl
  · exact key _ h1
  · exact key _ h2

/-! ## Local accesses -/

private theorem addr_lb {c : Nat} {S : BitVec 64} (hlb : L.localBase + 128 ≤ 2 ^ 32)
    (hc : c + S.toNat ≤ 128) :
    wrapAddr 64 (add64 (Loader.lb L c) S) 0 = L.localBase + c + S.toNat := by
  simp only [wrapAddr, truncBits, add64, r64, Loader.lb, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt]
  omega

private theorem addr_off {c : Nat} {off : Int} (hlb : L.localBase + 128 ≤ 2 ^ 32)
    (ho : off = 0 ∨ off = 8) (hc : c ≤ 32) :
    wrapAddr 64 (Loader.lb L c) off = L.localBase + c + off.toNat := by
  rcases ho with rfl | rfl <;>
    simp only [wrapAddr, truncBits, Loader.lb, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt] <;> omega

private theorem shl2 (it : Fin 2) : (shl64 (Loader.m64 ((it.val : Nat) : Int)) 2).toNat =
    4 * it.val := by fin_cases it <;> rfl

private theorem shl3 (it : Fin 2) : (shl64 (Loader.m64 ((it.val : Nat) : Int)) 3).toNat =
    8 * it.val := by fin_cases it <;> rfl

private theorem wu4 (it : Fin 2) : (Loader.wideU4 (i32 ((it.val : Nat) : Int))).toNat =
    4 * it.val := by fin_cases it <;> rfl

private theorem ld_rd_loc (hp : Pre p L m) {g w pc : Nat} {d : Loader.D} {a : Acc}
    {bs : List (Option Byte)}
    (hev : Loader.Ev p L g w d ⟨pc, .rd a bs⟩) (hl : a.loc.space = .local) :
    ∃ o, a.loc = ⟨.local, g, L.localBase + o⟩ ∧ o + a.size ≤ 128 := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp [Loader.Ev, Loader.wordAcc, Loader.lacc, Loc.at] at hev <;>
    (try split at hev) <;> (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all
  all_goals have hlb := hp.localMemory.2.1
  case ptP it =>
    have := shl2 it; have := it.isLt
    exact ⟨96 + 4 * it.val, by rw [addr_lb hlb (by omega), shl2]; omega, by omega⟩
  case ptR it =>
    have := shl2 it; have := it.isLt
    exact ⟨64 + 4 * it.val, by rw [addr_lb hlb (by omega), shl2]; omega, by omega⟩
  all_goals
    rename_i h _
    have := kk.isLt
    rw [addr_off hlb (by split <;> simp) (by omega)]
    refine ⟨_, by rw [Nat.add_assoc, Nat.add_assoc], ?_⟩
    split <;> simp <;> omega

private theorem ld_wr_loc (hp : Pre p L m) {g w pc : Nat} {d : Loader.D} {a : Acc} {bs : List Byte}
    (hev : Loader.Ev p L g w d ⟨pc, .wr a bs⟩) :
    ∃ o, a.loc = ⟨.local, g, L.localBase + o⟩ ∧ o + a.size ≤ 128 := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp [Loader.Ev, Loader.wordAcc, Loader.lacc, Loc.at] at hev <;>
    (try split at hev) <;> (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all
  all_goals have hlb := hp.localMemory.2.1
  case pgSt it _ =>
    have := wu4 it; have := it.isLt
    exact ⟨96 + 4 * it.val, by rw [addr_lb hlb (by omega), wu4]; omega, by omega⟩
  case rwSt it _ =>
    have := wu4 it; have := it.isLt
    exact ⟨64 + 4 * it.val, by rw [addr_lb hlb (by omega), wu4]; omega, by omega⟩
  all_goals
    rename_i it _ _
    have := shl3 it; have := it.isLt
    split
    · exact ⟨32 + 8 * it.val, by rw [addr_lb hlb (by omega), shl3]; omega, by omega⟩
    · exact ⟨8 * it.val, by rw [addr_lb hlb (by omega), shl3]; omega, by omega⟩

section Roles
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : V5.Frame.Tracked (Thread.ctl p L) X)
include hp hX htr

private theorem soft_rd_nl {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hw : Iface.warp L g < 8) (he : At X g k ⟨pc, .rd a bs⟩) :
    a.loc.space ≠ .local := by
  have hub : ∀ f, (Event.mk pc (.rd a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := TraceSoft.soft_state hp hX htr hw he hub (by simp)
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hg he hub hσ
  have hx := TraceSoft.evX_at hp hX hg hw he hub hσ
  rcases TraceSoft.rd_site hE rfl with ⟨b, c, hs⟩ | ⟨s, hs⟩ | hs | hs | hs
  · simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', h1, -⟩ := hx
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1, h1]; simp
  all_goals
    simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', h1⟩ := hx
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1, h1]; simp

private theorem soft_wr_nl {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hg : g < L.threads) (hw : Iface.warp L g < 8) (he : At X g k ⟨pc, .wr a bs⟩) :
    a.loc.space ≠ .local := by
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := TraceSoft.soft_state hp hX htr hw he hub (by simp)
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hg he hub hσ
  have hx := TraceSoft.evX_at hp hX hg hw he hub hσ
  rcases TraceSoft.wr_site hE rfl with ⟨pl, hs⟩ | ⟨j, hs⟩ <;>
  · simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk', hl, -⟩ := hx
    simp only [Kind.wr.injEq] at hk'
    rw [hk'.1, hl]; simp [statLoc]

private theorem corr_rd_nl {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hw : IsCorr L g) (he : At X g k ⟨pc, .rd a bs⟩) : a.loc.space ≠ .local := by
  obtain ⟨d, t, ins, o, -, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX htr hw he (.inl ⟨_, _, rfl⟩)
  rcases TraceCorr.rd_site hev with hs | ⟨st, hs⟩
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf (by simp) hs
    simp only [Kind.rd.injEq] at h
    rw [h.1]; simp
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq] at h
    rw [h.1]; simp [statLoc]

private theorem corr_wr_nl {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hw : IsCorr L g) (he : At X g k ⟨pc, .wr a bs⟩) : a.loc.space ≠ .local := by
  obtain ⟨d, t, ins, o, -, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX htr hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st, j, h, hs⟩ | ⟨h, hs⟩
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    rw [hk.1]; simp [stageLoc]
  · obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    rw [hk.1]; simp

private theorem mma_rd_nl {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hm : IsMma L g) (he : At X g k ⟨pc, .rd a bs⟩) :
    a.loc.space ≠ .local := by
  have hub : ∀ f, (Event.mk pc (.rd a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hub rfl
  rcases TraceMma.role_event hp hX hσ he hub with ⟨s, rfl, h⟩ | ⟨c, rfl, hev⟩
  · rcases h with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases h
  · by_cases hs : c.site = .ldAlloc
    · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
      obtain ⟨ra, bs', hk, hloc, -⟩ := TraceMma.ldAlloc_event hp hat hc hf hs
      simp only [Kind.rd.injEq] at hk
      rw [hk.1, hloc]; simp
    · obtain ⟨s, v⟩ := c
      simp only at hs
      cases s <;> simp [Mma.Ev, Mma.wordAcc, globalLoc] at hev hs <;>
        (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all

private theorem mma_wr_nl {g k pc : Nat} {a : Acc} {bs : List Byte}
    (hg : g < L.threads) (hm : IsMma L g) (he : At X g k ⟨pc, .wr a bs⟩) :
    a.loc.space ≠ .local := by
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨-, d, hσ⟩ := TraceMma.in_mma hp hX htr hg hm he hub rfl
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  rcases TraceMma.role_event hp hX hσ he hub with ⟨s, rfl, -⟩ | ⟨c, rfl, hev⟩
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hx : s.exit = none := by
      cases s <;> first | rfl | exact absurd hσ (fun h => TraceMma.not_enter hk h)
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, bs', h⟩
    · cases h
    · cases h
    · simp only [Event.mk.injEq, Kind.wr.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp
  · have := TraceMma.ev_kind hev
    simp [TraceMma.CodeKind] at this

omit hX htr in
private theorem warp_lt (g : Nat) : Thread.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Thread.warp; omega

/-- **The local accesses are the loader lanes' own 128 bytes.** -/
theorem localBytes : LocalBytes m X := by
  intro i a w hA hl l hcov
  obtain ⟨g, k⟩ := i
  have key : ∀ pc kd, X.get (g, k) = some ⟨pc, kd⟩ → ((∃ bs, kd = .rd a bs) ∨
      ∃ bs, kd = .wr a bs) → m l ≠ none := by
    intro pc kd he hk
    have hg := Frame.lt_of_get hX he
    have hub : ∀ f, kd ≠ .ub f := by
      rintro f rfl; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hloc : ∃ o, a.loc = ⟨.local, g, L.localBase + o⟩ ∧ o + a.size ≤ 128 := by
      rcases start_or_role hp hX htr he hub with hs | hq
      · exfalso
        rcases TraceStart.start_kind hp hX hg he hub hs with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
      have hw16 := warp_lt hp g
      cases hr : Role.ofWarp (Thread.warp L g) with
      | softmax =>
        have hw := TraceSoft.ofWarp_soft hr
        rcases hk with ⟨bs, rfl⟩ | ⟨bs, rfl⟩
        · exact absurd hl (soft_rd_nl hp hX htr hg hw he)
        · exact absurd hl (soft_wr_nl hp hX htr hg hw he)
      | correction =>
        have hw := TraceCorr.isCorr_of hr
        rcases hk with ⟨bs, rfl⟩ | ⟨bs, rfl⟩
        · exact absurd hl (corr_rd_nl hp hX htr hw he)
        · exact absurd hl (corr_wr_nl hp hX htr hw he)
      | mma =>
        have hw : IsMma L g := by
          unfold Role.ofWarp at hr; change Thread.warp L g = 12
          split_ifs at hr; omega
        rcases hk with ⟨bs, rfl⟩ | ⟨bs, rfl⟩
        · exact absurd hl (mma_rd_nl hp hX htr hg hw he)
        · exact absurd hl (mma_wr_nl hp hX htr hg hw he)
      | epilogue =>
        rw [hr] at hq
        obtain ⟨-, d, hσ⟩ := hq
        have hev := TraceEpi.ev hp hX he hub hσ
        rcases hk with ⟨bs, rfl⟩ | ⟨bs, rfl⟩
        · exfalso
          rcases d with ⟨s⟩
          cases s <;> simp [Epilogue.Ev, Epilogue.wordAcc, globalLoc] at hev <;>
            (try obtain ⟨_, -, rfl, -⟩ := hev) <;> simp_all
        · have hd := TraceEpi.epiKind hev
          simp [TraceEpi.EpiKind] at hd
      | loader b =>
        rw [hr] at hq
        obtain ⟨d, -, hEv, -⟩ := TraceLoader.at_ld hp hX hq he hub
        rcases hk with ⟨bs, rfl⟩ | ⟨bs, rfl⟩
        · exact ld_rd_loc hp hEv hl
        · exact ld_wr_loc hp hEv
      | stub r =>
        exfalso; unfold Role.ofWarp at hr; split_ifs at hr; omega
    obtain ⟨o, ho, hz⟩ := hloc
    obtain ⟨c1, c2, c3, c4⟩ := hcov
    obtain ⟨sp, ct, ad⟩ := l
    rw [ho] at c1 c2 c3 c4
    simp only at c1 c2 c3 c4
    have := hp.localMemory.2.2 g hg (ad - L.localBase) (by omega)
    rw [show L.localBase + (ad - L.localBase) = ad by omega] at this
    rwa [c1, c2]
  rcases hA with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
  · exact key pc _ he (.inl ⟨bs, rfl⟩)
  · exact key pc _ he (.inr ⟨bs, rfl⟩)
  · exact (noAtomicEvent hX he).elim

end Roles

/-- **ERR-UNALLOCATED-ACCESS**: every byte an access touches, and every mbarrier operand, is
allocated. -/
theorem noUnalloc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    {D : Nat → RowData} (hv : ValueFacts p L X (Thread.tileMap p L) D)
    (hrd : GlobalReads m X) : ¬ Unalloc m X := by
  have hloc : LocalBytes m X := localBytes hp hX htr
  rintro (⟨r, a, l, hT, hcov, hn⟩ | ⟨e, o, l, hu, hcov, hn⟩)
  swap
  · exact uses_alloc hp hX ht hu hcov hn
  rcases hT with ⟨w, hi⟩ | ⟨i, bs, -, pc, he⟩
  swap
  · exact V5.Cert.noNc_of_assumptions hX noNcLoads' he
  rcases r with ⟨g, k⟩ | ⟨i, part⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, nw, pc, he⟩
    · have hg := Frame.lt_of_get hX he
      by_cases hs : a.loc.space = .shared
      · exact rd_sh_alloc hp hmem hg he hs hcov hn
      by_cases hl : a.loc.space = .local
      · exact hloc (.inl ⟨bs, ⟨pc, he⟩, rfl⟩) hl l hcov hn
      · exact hrd he hs hl l hcov hn
    · have hg := Frame.lt_of_get hX he
      have hw : X.Intent (.thread (g, k)) a true := .inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩)
      rcases hmem.wr_space hw with hs | hl | hgl
      · exact wr_sh_alloc hp hmem hg he hs hcov hn
      · exact hloc (.inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩)) hl l hcov hn
      · exact hp.outputs l (hmem.wr_global hw hgl hcov) hn
    · exact noAtomicEvent hX he
  · obtain ⟨hw, hfp⟩ := hi
    cases part with
    | mmaRead isB idx =>
      obtain ⟨hsz, hfp⟩ := hfp
      rw [covers_one hsz hcov] at hn
      rcases hfp with ⟨d, s, acc, mask, hmi, hb⟩ | ⟨c, kk, cta, ⟨pc, he⟩, -⟩
      · exact mma_alloc hp hX ht hmi hb hn
      · obtain ⟨g, k⟩ := i
        exact ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl
    | readStore x y z =>
        obtain ⟨s, addr, ⟨pc, he⟩, hrl, hsz⟩ := hfp
        rw [covers_one hsz hcov] at hn
        obtain ⟨g, k⟩ := i
        have hg := Frame.lt_of_get hX he
        obtain ⟨st, hst, -⟩ := ht.epi.store hg (hmem.store_epi hg he) he rfl
        exact sh_contains hp (cta_lt hp hg) (hst x y z _ hrl) hn
    | readLoad x y z =>
        obtain ⟨s, addr, hiss, hrl, hsz⟩ := hfp
        rw [covers_one hsz hcov] at hn
        rw [TensorCopy.readLoc_source] at hrl
        obtain ⟨slot, -, hsl⟩ := Option.bind_eq_some_iff.mp hrl
        split at hsl
        · rename_i b hb
          obtain ⟨⟨v, hv'⟩, -⟩ :=
            ValuesLoader.tensor_inputs hp hX htr ht.ring i addr s hiss slot b hb
          rw [← Option.some.inj hsl, hv'] at hn; cases hn
        · cases hsl
    | readPrefetch x y z =>
        obtain ⟨s, addr, hiss, -⟩ := hfp
        exact noTensorPrefetch hX hiss
    | readCopy =>
        rcases hfp with ⟨s, ⟨pc, he⟩, rfl⟩ | ⟨pc, he⟩
        · obtain ⟨g, k⟩ := i
          have hg := Frame.lt_of_get hX he
          rcases hv.ld.kv_any hg (hmem.copy_ld hg he) he with hz | ⟨hz, lay, page, h, r, d, hl,
            hpg, hh, hr, hd, hd8, hloc'⟩
          · obtain ⟨-, -, c3, c4⟩ := hcov; omega
          · exact kv_alloc hp hl hpg hh hr hd hd8 hz hloc' hcov hn
        · obtain ⟨g, k⟩ := i
          exact hmem.no_bulkPrefetch (Frame.lt_of_get hX he) he
    | writeStore x y z =>
        have hw' : X.Intent (.async i (.write (.store x y z))) a true := ⟨rfl, hfp⟩
        obtain ⟨s, addr, -, hwl, -⟩ := hfp
        have hgl : a.loc.space = .global := Execution.store_writeLoc_global hwl
        exact hp.outputs l (hmem.wr_global hw' hgl hcov) hn
    | writeLoad x y z =>
        obtain ⟨s, addr, ⟨pc, he⟩, hwl, hsz⟩ := hfp
        rw [covers_one hsz hcov] at hn
        obtain ⟨g, k⟩ := i
        have hg := Frame.lt_of_get hX he
        obtain ⟨-, st, h | h⟩ := hmem.tma_box hg he hwl
        · exact sh_contains hp (cta_lt hp hg) h.2 hn
        · exact sh_contains hp (cta_lt hp hg) h.2 hn
    | writeCta c =>
        obtain ⟨s, targets, hci, -⟩ := hfp
        exact noClcIssue hX hci
    | writeCopy =>
        obtain ⟨s, ⟨pc, he⟩, -, rfl⟩ := hfp
        obtain ⟨g, k⟩ := i
        have hg := Frame.lt_of_get hX he
        exact sh_contains hp (cta_lt hp hg)
          (ht.ld.kv_dst hg (hmem.copy_ld hg he) he rfl l hcov) hn
    | writeElem j =>
        obtain ⟨s, hCopy, hElem⟩ := hfp
        simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets,
          (actualCopyShape hX hCopy).whole] at hElem
    | oldStore x y z =>
        obtain ⟨s, addr, hiss, hred, -⟩ := hfp
        rw [(actualTensorStoreForm hX hiss).2.2] at hred
        cases hred
    | oldElem j =>
        obtain ⟨s, red, hCopy, hw, -⟩ := hfp
        rw [(actualCopyShape hX hCopy).whole] at hw
        cases hw
    | _ => exact hfp.elim

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Unalloc

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Aligned
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## `setmaxnreg` -/

private def initPcs : List Nat := [179, 1907, 2769, 3102, 7746]

private theorem initCode : initPcs.all (fun pc => match kernel.code[pc]? with
    | some ins => opEventClass ins.op == .setMaxReg
    | none => false) = true := by kernel_rfl

private theorem init_pc_role (g : Nat) (r : Role) (hr : ∀ x, r ≠ .stub x) :
    (roleCtl p L g r).pc (roleCtl p L g r).init ∈ initPcs := by
  cases r with
  | stub x => exact (hr x rfl).elim
  | loader b =>
    cases b
    · rw [show (roleCtl p L g (.loader false)).pc (roleCtl p L g (.loader false)).init = 179
        from rfl]; decide
    · rw [show (roleCtl p L g (.loader true)).pc (roleCtl p L g (.loader true)).init = 179
        from rfl]; decide
  | softmax =>
    rw [show (roleCtl p L g .softmax).pc (roleCtl p L g .softmax).init = 3102 from rfl]; decide
  | correction =>
    rw [show (roleCtl p L g .correction).pc (roleCtl p L g .correction).init = 7746 from rfl]
    decide
  | mma => rw [show (roleCtl p L g .mma).pc (roleCtl p L g .mma).init = 1907 from rfl]; decide
  | epilogue =>
    rw [show (roleCtl p L g .epilogue).pc (roleCtl p L g .epilogue).init = 2769 from rfl]; decide

private theorem init_pc_mem (hp : Pre p L m) (g : Nat) :
    (roleCtl p L g (Role.ofWarp (warp L g))).pc (roleCtl p L g (Role.ofWarp (warp L g))).init ∈
      initPcs := by
  have hw : warp L g < 16 := by
    have hb := hp.block
    have := Nat.mod_lt g (show 0 < L.block by omega)
    unfold warp; omega
  refine init_pc_role g _ fun x hx => ?_
  unfold Role.ofWarp at hx
  split_ifs at hx; omega

private theorem init_class (hp : Pre p L m) (g : Nat) {ins : Instr}
    (hc : kernel.code[(roleCtl p L g (Role.ofWarp (warp L g))).pc
      (roleCtl p L g (Role.ofWarp (warp L g))).init]? = some ins) :
    opEventClass ins.op = .setMaxReg := by
  have h := List.all_eq_true.mp initCode _ (init_pc_mem hp g)
  rw [hc] at h
  simpa using h

/-- The roles' rows (`Facts.RoleFacts`), as `NextLag.wl_roleFacts`. -/
private theorem roleFacts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) : Facts.RoleFacts p L X where
  ld b := TraceLoader.rows hp hX b
  mma := TraceMma.rows hp hX htr
  soft := TraceSoft.rows p hp hX htr
  corr := TraceCorr.rows_of hp hX htr fun hg _ he => hf.sched.ldst_shape hg he
  epi := TraceEpi.rows hp hX htr

/-- **The request of a role**: a role state follows the role's first state, whose event is a
`setmaxnreg` request at the role's first pc. -/
private theorem entry_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {e : Event} {i : Role} {d : (roleCtl p L g i).D} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ j ≤ k, ∃ inc n inst, X.get (g, j) = some ⟨(roleCtl p L g (Role.ofWarp (warp L g))).pc
      (roleCtl p L g (Role.ofWarp (warp L g))).init, .setMaxReg inc n inst⟩ := by
  have hi := no_stub hp hX hg hσ
  subst hi
  obtain ⟨k0, hk0, s, e0, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ej, hej⟩ := get_of_lt (X := X) (g := g) (k := k0 + 1) (by omega)
  have hubj : ∀ f, ej.kind ≠ .ub f := by
    rcases Nat.lt_or_ge (k0 + 1) k with hlt | hge
    · exact not_last hX hej (by omega)
    · obtain rfl : k0 + 1 = k := by omega
      rw [he] at hej; cases hej; exact hub
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX hej hubj h3
  have hcls := fires_eventClass hf
  rw [init_class hp g hc] at hcls
  have hpc := PTX.Proof.fires_event_pc hf
  obtain ⟨pc, kd⟩ := ej
  simp only at hpc hubj hcls
  subst hpc
  cases kd <;> simp only [EventInClass] at hcls
  case setMaxReg inc n inst => exact ⟨k0 + 1, by omega, inc, n, inst, hej⟩
  case ub f => exact (hubj f rfl).elim

/-- A request is the first event of its role, at the role's first state (`NextLag.req_entry`). -/
private theorem req_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hr : Facts.RoleFacts p L X)
    {g i pc n inst : Nat} {inc : Bool} (hg : g < L.threads)
    (he : X.get (g, i) = some ⟨pc, .setMaxReg inc n inst⟩) :
    Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨Role.ofWarp (warp L g),
        (roleCtl p L g (Role.ofWarp (warp L g))).init⟩)) := by
  rcases Facts.dispatch hp hX ht he (fun _ h => by cases h) with hs | hq
  · rcases TraceStart.start_kind hp hX hg he (fun _ h => by cases h) hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  have hfirst := ((Facts.rows_of hp hr g).reg hg hq he rfl).1
  obtain ⟨-, d, hd⟩ := hq
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hd
  have hk : k0 + 1 = i := by
    by_contra hne
    exact hfirst (k0 + 1) (by omega) ⟨rfl, _, h3⟩
  subst hk
  exact h3

/-- A request's pc is its role's first pc. -/
private theorem req_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) {g i pc n inst : Nat}
    {inc : Bool} (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .setMaxReg inc n inst⟩) :
    pc = (roleCtl p L g (Role.ofWarp (warp L g))).pc
      (roleCtl p L g (Role.ofWarp (warp L g))).init := by
  have hr := roleFacts hp hX htr ht
  have h3 := req_entry hp hX htr hr hg he
  obtain ⟨t, ins, o, -, -, -, hf⟩ := fires hp hX he (fun _ h => by cases h) h3
  exact PTX.Proof.fires_event_pc hf

private theorem init_pc_eq (g h : Nat) (r : Role) :
    (roleCtl p L g r).pc (roleCtl p L g r).init = (roleCtl p L h r).pc (roleCtl p L h r).init := by
  cases r <;> rfl

/-- **The `setmaxnreg` class of ERR-ALIGNED-MISMATCH**: the lanes of a warp make their request at
one pc, and no participant exits before its request. -/
theorem alignedReg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) :
    ¬ (AlignedClass.setMaxReg.Divergent L kernel X ∨ AlignedClass.setMaxReg.Exited L kernel X) := by
  rintro (⟨e, f, pe, pf, ke, kf, hw, he, hf, hme, hmf, -, -, hne⟩ |
    ⟨e, f, ev, hpart, he, hm, -, ⟨pcx, hx⟩, hshort⟩)
  · obtain ⟨inc, n, inst, rfl⟩ := isRequest_kind hme
    obtain ⟨inc', n', inst', rfl⟩ := isRequest_kind hmf
    have hg : e.1 < L.threads := hw.1.1
    have hh : f.1 < L.threads := hw.1.2.1
    have h1 := req_pc hp hX ht htr hg he
    have h2 := req_pc hp hX ht htr hh hf
    have hww : warp L f.1 = warp L e.1 := hw.2.symm
    rw [hww, init_pc_eq f.1 e.1] at h2
    rcases hne with hne | hne
    · exact hne (h1.trans h2.symm)
    · exact hne rfl
  · obtain ⟨pe, ke⟩ := ev
    obtain ⟨inc, n, inst, rfl⟩ := isRequest_kind hm
    have hg : e.1 < L.threads := Frame.lt_of_get hX he
    have hf : f.1 < L.threads := Frame.lt_of_get hX hx
    -- no request before `e`
    have h0 : ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest = 0 := by
      apply List.countP_eq_zero.mpr
      intro ev hmem hev
      obtain ⟨j, hj, hjev⟩ := List.getElem_of_mem hmem
      rw [List.length_take] at hj
      have hget : X.get (e.1, j) = some ev := by
        change (X.tr e.1)[j]? = some ev
        rw [← hjev, List.getElem_take]; exact List.getElem?_eq_getElem _
      obtain ⟨pc', kd⟩ := ev
      obtain ⟨inc', n', inst', rfl⟩ := isRequest_kind hev
      have := ht.sched.reg_once hg hget he rfl rfl
      omega
    have hs : (X.tr f.1).countP SetMaxNReg.isRequest = 0 := by
      have := hshort
      change (X.tr f.1).countP SetMaxNReg.isRequest ≤
        ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest at this
      omega
    -- the exited thread made its request
    have hub : ∀ x, (Event.mk pcx .exit).kind ≠ .ub x := fun x h => by cases h
    rcases role_at hp hX htr hx hub rfl with ⟨s, hsσ⟩ | ⟨d, hσ⟩
    · rcases TraceStart.start_kind hp hX hf hx hub ⟨s, hsσ⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    · obtain ⟨j, -, inc', n', inst', hj⟩ := entry_req hp hX hf hx hub hσ
      have hmem : (⟨_, .setMaxReg inc' n' inst'⟩ : Event) ∈ X.tr f.1 :=
        List.mem_of_getElem? hj
      have := (List.countP_pos_iff (p := SetMaxNReg.isRequest)).mpr ⟨_, hmem, rfl⟩
      omega

/-! ## `barrier{.cta}` -/

private theorem barAlignedCode : kernel.code.all (fun ins =>
    !(opEventClass ins.op == .barSync || opEventClass ins.op == .barArrive) ||
      ins.op.aligned) = true := by kernel_rfl

/-- Every CTA-barrier event is at an aligned instruction. -/
private theorem bar_aligned (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (he : X.get i = some ⟨pc, .bar id cnt md⟩) : kernel.alignedAt pc = true := by
  rcases get_source hX he with ⟨_, hu⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hu
  have hcls := fires_eventClass hf
  have hn := List.all_eq_true.mp barAlignedCode ins (List.mem_of_getElem? hc)
  simp only [Kernel.alignedAt]
  change kernel.code[pc]? = some ins at hc
  rw [hc]
  cases hcl : opEventClass ins.op <;> rw [hcl] at hcls <;>
    simp only [EventInClass] at hcls <;> simp_all

/-- **The barrier exit clause**: the only barriers without a thread count are the startup's,
each thread's first barrier event, which every thread makes before it exits. -/
theorem barExited (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) :
    ¬ AlignedClass.bar.Exited L kernel X := by
  rintro ⟨e, f, ev, -, he, hm, -, ⟨pcx, hx⟩, hshort⟩
  have hr := roleFacts hp hX htr ht
  -- a barrier event without a count is the thread's barrier-0 event, the first barrier event
  have hfirst : ∀ {g i pc id md}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id none md⟩ →
      ((X.tr g).take i).countP Execution.isBar = 0 ∧ id = Iface.barStart := by
    intro g i pc id md hg hgi
    have hc := ht.sched.bar_count hg hgi rfl
    have hid : id = Iface.barStart := by
      unfold Iface.barCount at hc; split_ifs at hc with h1; exact h1
    subst hid
    have hs := Facts.start_of_bar0 hp hX htr hr hg hgi
    have h0 := (TraceStart.start_bar_first hp hX hgi rfl hs).2
    refine ⟨?_, rfl⟩
    rw [← h0]
    unfold Iface.pre
    congr 1
    funext x
    obtain ⟨pc, kd⟩ := x
    cases kd <;> rfl
  obtain ⟨pe, ke⟩ := ev
  have hg : e.1 < L.threads := Frame.lt_of_get hX he
  have hfg : f.1 < L.threads := Frame.lt_of_get hX hx
  -- `e`'s ordinal is 0
  have hk0 : ((X.tr e.1).take e.2).countP (kernel.isAlignedCtaBar) = 0 := by
    cases ke <;> simp [AlignedClass.exitMember, Kernel.isAlignedCtaBar] at hm
    rename_i id cnt md
    cases cnt with
    | some _ => simp at hm
    | none =>
      have h := (hfirst hg he).1
      apply Nat.eq_zero_of_le_zero
      rw [← h]
      apply List.countP_mono_left
      intro x _ hx'
      obtain ⟨pc, kd⟩ := x
      cases kd <;> simp only [Kernel.isAlignedCtaBar, Bool.false_eq_true] at hx'
      rfl
  -- the exited thread made the startup's barrier event
  obtain ⟨j, -, pc', cnt, hj⟩ := ht.ring.exit_bar0 hfg hx
  have hcnt := ht.sched.bar_count hfg hj rfl
  simp only [Iface.barCount, ↓reduceIte] at hcnt
  subst hcnt
  have hal := bar_aligned hX hj
  have hmem := List.mem_of_getElem? hj
  have hpos : 0 < (X.tr f.1).countP (kernel.isAlignedCtaBar) :=
    List.countP_pos_iff.mpr ⟨_, hmem, hal⟩
  have := hshort
  change (X.tr f.1).countP (kernel.isAlignedCtaBar) ≤
    ((X.tr e.1).take e.2).countP (kernel.isAlignedCtaBar) at this
  omega

/-- **The barrier pcs in closed form**: a lane's `n`-th CTA-barrier event is at pc
`P (cta) (warp) n`. Lane-local; the remaining open premise of the barrier divergence clause. -/
@[expose] def BarPcs (L : Launch) (X : Execution) : Prop :=
  ∃ P : Nat → Nat → Nat → Nat, ∀ {g k pc id cnt md}, g < L.threads →
    X.get (g, k) = some ⟨pc, .bar id cnt md⟩ →
    pc = P (Iface.cta L g) (warp L g) (((X.tr g).take k).countP Execution.isBar)

theorem barDivergent_of (hB : BarPcs L X) :
    ¬ AlignedClass.bar.Divergent L kernel X := by
  obtain ⟨P, hP⟩ := hB
  rintro ⟨e, f, pe, pf, ke, kf, hw, he, hf, hme, hmf, hk, -, hne⟩
  have hg : e.1 < L.threads := hw.1.1
  have hh : f.1 < L.threads := hw.1.2.1
  cases ke <;> simp [AlignedClass.member, Execution.isBar] at hme
  cases kf <;> simp [AlignedClass.member, Execution.isBar] at hmf
  rw [AlignedClass.operands, AlignedClass.operands] at hne
  have h1 := hP hg he
  have h2 := hP hh hf
  have hc : Iface.cta L e.1 = Iface.cta L f.1 := hw.1.2.2
  have hww : warp L e.1 = warp L f.1 := hw.2
  change ((X.tr e.1).take e.2).countP Execution.isBar =
    ((X.tr f.1).take f.2).countP Execution.isBar at hk
  rw [hc, hww, hk, ← h2] at h1
  rcases hne with hne | hne
  · exact hne h1
  · exact hne rfl

/-- **The barrier class**, given the closed-form barrier pcs. -/
theorem alignedBar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Iface.ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hB : BarPcs L X) :
    ¬ (AlignedClass.bar.Divergent L kernel X ∨ AlignedClass.bar.Exited L kernel X) := by
  rintro (h | h)
  · exact barDivergent_of hB h
  · exact barExited hp hX ht htr h

/-! ## `tcgen05` -/

/-- **The warp-collective `tcgen05` events in closed form** (lane-local; the open premise of the
`tcgen05` class): a lane's `n`-th collective is at pc `(P c w n).1` with static part
`(P c w n).2`, there are `N c w` of them, and a lane exits only after all of them. -/
@[expose] def TcSched (L : Launch) (X : Execution) : Prop :=
  ∃ (P : Nat → Nat → Nat → Nat × TcKind) (N : Nat → Nat → Nat),
    (∀ {g k pc kd}, g < L.threads → X.get (g, k) = some ⟨pc, .tc kd⟩ →
      isTcColl ⟨pc, .tc kd⟩ = true →
      (pc, tcStatic kd) = P (Iface.cta L g) (warp L g) (((X.tr g).take k).countP isTcColl) ∧
      ((X.tr g).take k).countP isTcColl < N (Iface.cta L g) (warp L g)) ∧
    ∀ {g k pc}, g < L.threads → X.get (g, k) = some ⟨pc, .exit⟩ →
      N (Iface.cta L g) (warp L g) ≤ (X.tr g).countP isTcColl

/-- **The `tcgen05` class**, given the closed-form collectives. -/
theorem alignedTc (hT : TcSched L X) :
    ¬ (AlignedClass.tc.Divergent L kernel X ∨ AlignedClass.tc.Exited L kernel X) := by
  obtain ⟨P, N, hP, hN⟩ := hT
  rintro (h | h)
  · obtain ⟨e, f, k, pc, pc', ke, kf, hw, hek, hfk, he, hf, hne⟩ :=
      (AlignedClass.divergent_tc_iff L).mp h
    have hg : e.1 < L.threads := hw.1.1
    have hh : f.1 < L.threads := hw.1.2.1
    have hme : isTcColl ⟨pc, .tc ke⟩ = true := by
      obtain ⟨⟨ev, he', hm⟩, -⟩ := hek; rw [he] at he'; cases he'; exact hm
    have hmf : isTcColl ⟨pc', .tc kf⟩ = true := by
      obtain ⟨⟨ev, hf', hm⟩, -⟩ := hfk; rw [hf] at hf'; cases hf'; exact hm
    have h1 := (hP hg he hme).1
    have h2 := (hP hh hf hmf).1
    have hc : Iface.cta L e.1 = Iface.cta L f.1 := hw.1.2.2
    have hww : warp L e.1 = warp L f.1 := hw.2
    rw [hc, hww, hek.2, ← hfk.2, ← h2] at h1
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h1
    rcases hne with hne | hne
    · exact hne rfl
    · exact hne h3
  · obtain ⟨e, f, k, hw, ⟨⟨ev, he, hm⟩, rfl⟩, ⟨⟨pcx, hx⟩, hshort⟩⟩ :=
      (AlignedClass.exited_tc_iff L).mp h
    have hg : e.1 < L.threads := hw.1.1
    have hh : f.1 < L.threads := hw.1.2.1
    obtain ⟨pc, kd⟩ := ev
    obtain ⟨a, rfl⟩ := isTcColl_kind hm
    have h1 := (hP hg he hm).2
    have h2 := hN hh hx
    have hc : Iface.cta L e.1 = Iface.cta L f.1 := hw.1.2.2
    have hww : warp L e.1 = warp L f.1 := hw.2
    rw [hc, hww] at h1
    omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Aligned

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A 4-byte global word of an input: a cumulative query offset, a used-K length or a page-table
entry. -/
@[expose] def InWord (p : Params) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ n, a.loc = globalLoc n ∧
    ((∃ b ≤ p.batch, n = p.cuQBase + 4 * b) ∨ (∃ b < p.batch, n = p.usedKBase + 4 * b) ∨
      ∃ b < p.batch, ∃ i < (p.kLength b + 15) / 16,
        n = p.pageTableBase + 4 * (b * p.pageTableStride + i))

private theorem hasValue_alloc {n : Nat} {v : Value} (hv : v.bytes = 4)
    (h : HasValue m (globalLoc n) v) {a : Acc} (ha : a.size = 4) (hl : a.loc = globalLoc n)
    {l : Loc} (hc : a.Covers l) : m l ≠ none := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hk : l = (globalLoc n).at (l.addr - n) := by
    obtain ⟨sp, c, ad⟩ := l
    simp only [globalLoc, Loc.at, hl] at h1 h2 h3 ⊢
    simp only [Loc.mk.injEq]
    refine ⟨h1, h2, ?_⟩
    omega
  rw [hk, h (l.addr - n) (by rw [hv]; simp only [hl, globalLoc] at h3 h4; omega)]
  simp

/-- **An input word is allocated.** -/
theorem inWord_alloc (hp : Pre p L m) {a : Acc} (h : InWord p a) {l : Loc} (hc : a.Covers l) :
    m l ≠ none := by
  obtain ⟨hs, n, hl, h⟩ := h
  rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, i, hi, rfl⟩
  · exact hasValue_alloc rfl (hp.cuQ b hb) hs hl hc
  · exact hasValue_alloc rfl (hp.usedK b hb) hs hl hc
  · exact hasValue_alloc rfl (hp.pageBytes b hb i hi) hs hl hc

theorem cuQ_word {n b : Nat} (hb : b ≤ p.batch) (h : n = p.cuQBase + 4 * b) :
    InWord p (Epilogue.wordAcc n) := ⟨rfl, n, rfl, .inl ⟨b, hb, h⟩⟩

theorem usedK_word {n b : Nat} (hb : b < p.batch) (h : n = p.usedKBase + 4 * b) :
    InWord p (Epilogue.wordAcc n) := ⟨rfl, n, rfl, .inr (.inl ⟨b, hb, h⟩)⟩

/-- **The scheduler's reads** (the output warp's table, shared by the softmax, correction and
output warps): at a state with the reference values, a read is of a cumulative query offset. -/
theorem epi_read (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : Fits p L g d ns nv) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hev : Epilogue.Ev p L g d ⟨pc, .rd a bs⟩) : InWord p a := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  cases hs : d.site <;> simp only [Epilogue.Ev, hs, reduceCtorEq, exists_false,
    or_false] at hev
  case word k' =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, -, -, hL, hrd⟩ := hF
    exact cuQ_word (reqN_le hp hl hrd) (rdAddr_eq hp hs hR hL hrd)
  case store => simp [Epilogue.isStore] at hev
  case q0 =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Fits, hs] at hF
    obtain ⟨R, bal, hC⟩ := hF
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Kind.rd.injEq] at hk
    rw [hk.1]
    refine cuQ_word (b := i) (by omega) ?_
    simp only [Epilogue.rdAddr, hs, hi]
    exact addrS_toNat0 hp (by omega)
  case q1 =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Fits, hs] at hF
    obtain ⟨R, bal, hC, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Kind.rd.injEq] at hk
    rw [hk.1]
    exact cuQ_word hib (by simp only [Epilogue.rdAddr, hs, hi]; exact addrS_toNat4 hp hib)


/-- **The global reads of role `r`** are of input words. -/
@[expose] def RoleReads (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ {g k pc a bs}, g < L.threads → Thread.InRole p L X g k r →
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → a.loc.space ≠ .shared → a.loc.space ≠ .local →
    InWord p a

section Roles
variable {S : CollSched L} (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (hI : InputWords p X) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
include hp hX hI hrb

/-- The output warp's reads. -/
theorem epi_reads (hS : EpiSched p L S) : RoleReads p L X .epilogue := by
  intro g k pc a bs hg hq he _ _
  obtain ⟨hr, d, hσ⟩ := hq
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hF := inv hp hX hI hS hg hr k d hk.le hσ hk (hrb g hg k)
  exact epi_read hp hF (TraceEpi.ev hp hX he (fun f h => by cases h) hσ)

/-- The softmax warps' reads. -/
theorem soft_reads (hS : TraceSoft.SoftSched p L S) : RoleReads p L X .softmax := by
  intro g k pc a bs hg hq he hsh _
  obtain ⟨hr, d, hσ⟩ := hq
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hevS, -⟩ := TraceSoft.fits_at hp hX hI hS hg hr hσ (hrb g hg k) he hub
  have hw : Iface.warp L g < 8 := TraceSoft.ofWarp_soft hr
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hR := TraceSoft.rd_ev hat hin.1 hc hf
  rcases TraceSoft.rd_site hevS rfl with ⟨b, c, hs⟩ | ⟨s, hs⟩ | hs | hs | hs
  · have hx := TraceSoft.evX_at hp hX hg hw he hub hσ
    simp only [TraceSoft.EvX, hs] at hx
    obtain ⟨a', bs', hk, hsp, -⟩ := hx
    simp only [Kind.rd.injEq] at hk
    rw [hk.1] at hsh
    exact absurd hsp hsh
  · exact epi_read hp hF (hR.1 (.inl ⟨s, hs⟩))
  · exact epi_read hp hF (hR.1 (.inr (.inl hs)))
  · exact epi_read hp hF (hR.1 (.inr (.inr hs)))
  · rcases hR.2 hs with ⟨bs', hk⟩ | ⟨f, hk⟩
    · simp only [Kind.rd.injEq] at hk
      rw [hk.1]
      rcases d with ⟨site, v, k', acc⟩
      simp only at hs; subst hs
      simp only [Fits, TraceSoft.toE, TraceSoft.siteE] at hF
      obtain ⟨R, bal, hC, -⟩ := hF
      obtain ⟨i, hi, hib⟩ := chosen_W hp hC
      exact usedK_word (b := i) (by omega) (TraceSoft.ukAddr_toNat hp (by omega) hi)
    · cases hk


/-- The correction warps' reads. -/
theorem corr_reads (hK : Corr.InputWordsK p X)
    (hS : ∃ pr, Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L)) :
    RoleReads p L X .correction := by
  intro g k pc a bs hg hq he hsh _
  obtain ⟨pr, hS⟩ := hS
  obtain ⟨hr, d, hσ⟩ := hq
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨hCF, hev, hEvE, -⟩ := Corr.cfits_at hp hX hI hK hS hg hr hσ (hrb g hg k) he hub
  obtain ⟨r, nv', hF, -⟩ := hCF
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  rcases TraceCorr.rd_site hev with (⟨k', hs⟩ | hs | hs | hs) | ⟨st, hs⟩
  all_goals try
    (have hs' : (Corr.toE d).site = Corr.siteE d.site := rfl
     rw [hs] at hs'
     simp only [Corr.EvE, hs', Corr.siteE] at hEvE
     exact epi_read hp hF hEvE)
  · obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hin hc hf hub (.inr (.inr (.inr hs)))
    have hs0 : (Corr.toE d).site = .ready 0 := by
      rcases d with ⟨site, v, kk⟩; simp only at hs; subst hs; rfl
    obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := Corr.mid_words hp hs0 hF
    have ha := Corr.ukAddr_eq (g := g) hp (by omega) hs (hch.trans hi)
    simp only [Kind.rd.injEq] at hk'
    rw [hk'.1]
    exact usedK_word (b := i) (by omega) ha
  · obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_stat hp hat hin hc hf hub hs
    simp only [Iface.statRd, Kind.rd.injEq] at hk'
    rw [hk'.1] at hsh
    exact absurd rfl hsh


/-- The MMA warp's reads. -/
theorem mma_reads (hU : TraceScanMma.UsedKWords p X) (hS : TraceScanMma.MmaSched p L S) :
    RoleReads p L X .mma := by
  intro g k pc a bs hg hq he hsh _
  obtain ⟨hr, d, hσ⟩ := hq
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  have hk := (List.getElem?_eq_some_iff.mp he).1
  rcases TraceMma.role_event hp hX hσ he hub with ⟨s, -, h⟩ | ⟨c, rfl, hev⟩
  · rcases h with ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases h
  obtain ⟨k0, -, hI'⟩ := TraceScanMma.inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hM, -⟩ := hI' hk (hrb g hg k)
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  cases hs : c.site <;> simp [Mma.Ev, hs] at hev
  case ldAlloc =>
    obtain ⟨ra, bs', hk, hloc, -⟩ := TraceMma.ldAlloc_event hp hat hc hf hs
    simp only [Kind.rd.injEq] at hk
    rw [hk.1, hloc] at hsh
    exact absurd rfl hsh
  all_goals
    have hM' := hM
    simp only [TraceScanMma.MFits, Mma.Site.early, hs] at hM'
    obtain ⟨ns', -, hF, -⟩ := hM'
  case word k' =>
    refine epi_read hp hF (pc := pc) (bs := bs) ?_
    simp only [Epilogue.Ev, TraceScanMma.pi_site, hs, TraceScanMma.piS]
    exact .inl ⟨bs, by rw [hev, TraceScanMma.wordAddr_eq hs]; rfl⟩
  case q0 =>
    refine epi_read hp hF (pc := pc) (bs := bs) ?_
    simp only [Epilogue.Ev, TraceScanMma.pi_site, hs, TraceScanMma.piS]
    rw [← hs] at hev
    exact .inl ⟨bs, by rw [hev, TraceScanMma.reqAddr_q0 hs]; rfl⟩
  case q1 =>
    refine epi_read hp hF (pc := pc) (bs := bs) ?_
    simp only [Epilogue.Ev, TraceScanMma.pi_site, hs, TraceScanMma.piS]
    rw [← hs] at hev
    exact .inl ⟨bs, by rw [hev, TraceScanMma.reqAddr_q1 hs]; rfl⟩
  case uk =>
    simp only [Fits, TraceScanMma.pi_site, hs, TraceScanMma.piS] at hF
    obtain ⟨R, bal, hC, -, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    have hch : Mma.chosen c.v.sc = W i := hi
    rw [hev]
    refine usedK_word (b := i) (by omega) ?_
    have e1 : Mma.reqAddr p c.v .uk = truncBits 64 (Mma.vbits (Mma.addrS p.usedKBase
        (Mma.chosen c.v.sc))) + BitVec.ofInt 64 0 := rfl
    rw [e1, hch]
    exact TraceScanMma.addrK_toNat hp (by omega)

end Roles


private theorem not_stub (hp : Pre p L m) (g : Nat) {x : Startup.Entry}
    (h : Role.ofWarp (Thread.warp L g) = .stub x) : False := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  have hw : Thread.warp L g < 16 := by unfold Thread.warp; omega
  revert h
  generalize Thread.warp L g = w at hw
  unfold Role.ofWarp
  split_ifs <;> first | omega | (intro h; cases h)

/-- **Every global read covers allocated bytes** (`LocalUb.Unalloc.GlobalReads`), from the roles'
scan schedules and the launch words; the loaders' reads (`hld`) are open. -/
theorem globalReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hI : InputWords p X)
    (hK : Corr.InputWordsK p X) (hU : TraceScanMma.UsedKWords p X)
    (hepi : EpiSched p L S) (hmma : TraceScanMma.MmaSched p L S)
    (hsoft : TraceSoft.SoftSched p L S)
    (hcorr : ∃ pr, Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hld : ∀ b, RoleReads p L X (.loader b)) : LocalUb.Unalloc.GlobalReads m X := by
  rintro ⟨g, k⟩ pc a bs he hsh hloc l hc
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  refine inWord_alloc hp ?_ hc
  rcases Thread.start_or_role hp hX htr he hub with hs | hq
  · rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  revert hq
  generalize hR : Role.ofWarp (Thread.warp L g) = r
  intro hq
  cases r with
  | softmax => exact soft_reads hp hX hI hrb hsoft hg hq he hsh hloc
  | correction => exact corr_reads hp hX hI hrb hK hcorr hg hq he hsh hloc
  | mma => exact mma_reads hp hX hI hrb hU hmma hg hq he hsh hloc
  | epilogue => exact epi_reads hp hX hI hrb hepi hg hq he hsh hloc
  | loader b => exact hld b hg hq he hsh hloc
  | stub x => exact (not_stub hp g hR).elim

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads

/-! # Role statements from the value machines (`CodeStrict`, `CodeSite`, `CodeFollows`) -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The value machine's steps of role `r` out of its followed states are strict. -/
@[expose] def CodeStrict (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ j (d : (Thread.role p L g r).D) e d',
    X.get (g, j) = some e →
    V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨r, d⟩)) →
    (Thread.role p L g r).next d e = some (some d') → (Thread.role p L g r).StepFor d e

/-- No site of role `r` fires undefined behaviour from a concrete state of a followed value
state. -/
@[expose] def CodeSite (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r →
    ∀ k (d : (Thread.role p L g r).D) e t o ins,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨r, d⟩)) →
    (Thread.role p L g r).AtD d t → (Thread.role p L g r).inv d →
    kernel.code[(Thread.role p L g r).pc d]? = some ins →
    Fires ((Thread.role p L g r).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    ∀ f, e.kind ≠ .ub f

/-- The value machine follows the lanes of role `r` wherever the control machine does. -/
@[expose] def CodeFollows (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ k c,
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some c) →
    ∃ s, V5.Frame.stateAt (Thread.code p L) X g k = some (some s) ∧ Thread.erase p L g s = c

/-- **A role's statement of `noUb` from its value machine**: strict value steps, safe value
sites, the value machine following the lanes, and the control machine's stop clause. -/
theorem roleNoUb_code (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {r : Role} (hs : CodeStrict p L X r) (hsite : CodeSite p L X r)
    (hf : CodeFollows p L X r) (hstop : RoleStop p L X r) : RoleNoUb p L X r := by
  intro g hg hw k d e he hσ
  have hub : ∀ f, e.kind ≠ .ub f := by
    obtain ⟨s, hs0, hse⟩ := hf g hg hw k _ hσ
    rcases s with s0 | ⟨i, dd⟩
    · cases hse
    · have hi := Thread.no_stub_code hp hX hg hs0
      rw [hw] at hi
      subst hi
      have hstrict : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
          V5.Frame.stateAt (Thread.code p L) X g j = some (some dj) →
          (Thread.code p L g).next dj ej = some (some (.inr ⟨_, dd⟩)) →
          (Thread.code p L g).StepFor dj ej := by
        intro j dj ej _ hej hdj hn
        rcases dj with s1 | ⟨i1, d1⟩
        · have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.role p L g)
              (Thread.exit L g)).StepFor (.inl s1) ej := SiteMachine.branch_inl_stepFor
            (fun hx => Startup.stepFor hp (fun r' hr' => by simp [Thread.exit, hr'] at hx) ej)
            (Thread.handoff hp hg)
          exact @h2
        · have hi1 := Thread.no_stub_code hp hX hg hdj
          rw [hw] at hi1
          subst hi1
          rcases hm : (Thread.role p L g _).next d1 ej with _ | _ | d1'
          · rw [Thread.br_next_inr, hm] at hn; cases hn
          · rw [Thread.br_next_inr, hm] at hn; cases hn
          · have h : (Thread.role p L g _).StepFor d1 ej := fun {_ _} =>
              hs g hg hw j d1 ej d1' hej hdj hm
            have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.role p L g)
                (Thread.exit L g)).StepFor (.inr ⟨_, d1⟩) ej := SiteMachine.branch_inr_stepFor h
            exact @h2
      obtain ⟨t, o, ins, hat, hin, hc, hfi⟩ :=
        V5.Frame.strict_site (fun _ hg' => Thread.sound hp hg') hX he hs0
        (fun _ => by
          obtain ⟨t, ht, ha, -⟩ := Startup.start_atD (g := g) hp
          exact ⟨t, ht, ha, by simp [SiteMachine.enter, Thread.exit]⟩) hstrict
      exact hsite g hg hw k dd e t o ins he hs0 hat hin hc hfi
  exact ⟨hub, hstop g hg hw k d e he hσ hub⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

/-! # The correction lanes' statement from the value machine -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Corr
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Open premise**: the bytes of every read of a correction lane at a followed correction
control state rebuild to a value. -/
@[expose] def CorrReads (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction →
    ∀ k (d : Correction.Control.D) pc a bs, X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
    ∃ v, rebuild 3 bs = .ok v

/-- **Open premise**: at the first pass's `tiles` site the divisions are defined for the tile
count the lane receives. -/
@[expose] def CorrDiv (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction →
    ∀ k (d : Correction.Control.D) pc md a b c x ok,
    X.get (g, k) = some ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ →
    V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
    d.site = .tiles false → Correction.afterTiles p L g d.scheduler x ≠ none

/-- The correction value step stops only at the exit, for an event of the site's shape whose
read bytes rebuild and, at the first pass's `tiles`, whose divisions are defined. -/
theorem dsucc_none {g : Nat} {d : Correction.D} {e : Event}
    (hev : Correction.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hrd : ∀ a bs, e.kind = .rd a bs → ∃ v, rebuild 3 bs = .ok v)
    (hdv : d.site = .tiles false → ∀ x, (∃ md a b c ok, e.kind = .shfl md a b c (.bits 32 x) ok) →
      Correction.afterTiles p L g d x ≠ none)
    (hn : Correction.succ p L g d e = none) : e.kind = .exit := by
  obtain ⟨pc, kd⟩ := e
  simp only at hub hrd hdv ⊢
  rcases d with ⟨site, v, k⟩
  simp only at hdv
  have hu : (∃ f, kd = Kind.ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site <;>
    simp only [Correction.Ev, Correction.rdOrUb, hu, or_false] at hev
  all_goals first
    | subst hev
    | (obtain ⟨_, h⟩ := hev; subst h)
    | (obtain ⟨_, _, h⟩ := hev; subst h)
    | (obtain ⟨_, _, _, h⟩ := hev; subst h)
    | (rcases hev with h | ⟨_, _, _, h⟩ <;> subst h)
  all_goals (try obtain ⟨_, hv⟩ := hrd _ _ rfl)
  all_goals (simp only [Correction.succ] at hn)
  all_goals (try simp only [hv] at hn)
  all_goals (repeat' split at hn)
  all_goals (try simp only [Correction.word32, Correction.real32, Correction.scale32,
    Correction.max32, reduceCtorEq, Option.map_eq_none_iff] at hn)
  all_goals (repeat' split at hn)
  all_goals (try simp at hn)
  all_goals (try contradiction)
  all_goals first
    | rfl
    | (exfalso; exact hdv (by simp_all) _ ⟨_, _, _, _, _, rfl⟩ hn)


/-- The correction control step stops only at the exit, for an event of the site's shape whose
read bytes rebuild and, at the first pass's `tiles`, whose divisions are defined. -/
theorem csucc_none {g : Nat} {d : Correction.Control.D} {e : Event}
    (hev : Correction.Control.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hrd : ∀ a bs, e.kind = .rd a bs → ∃ v, rebuild 3 bs = .ok v)
    (hdv : d.site = .tiles false → ∀ x, (∃ md a b c ok, e.kind = .shfl md a b c (.bits 32 x) ok) →
      Correction.afterTiles p L g d.scheduler x ≠ none)
    (hn : Correction.Control.succ p L g d e = none) : e.kind = .exit := by
  have hgen : Correction.succ p L g d.scheduler e = none → d.site ≠ .rvote 0 →
      d.site ≠ .rvote 1 → e.kind = .exit := fun h h0 h1 => by
    refine dsucc_none (d := d.scheduler) ?_ hub hrd hdv h
    rcases d with ⟨site, v, k⟩
    cases site <;> first | exact hev | (rename_i st; fin_cases st <;> simp_all)
  obtain ⟨pc, kd⟩ := e
  rcases d with ⟨site, v, k⟩
  have hu : (∃ f, kd = Kind.ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site
  case rvote st =>
    simp only [Correction.Control.Ev] at hev
    obtain ⟨_, _, h⟩ := hev
    subst h
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
  all_goals try
    refine hgen ?_ (by simp) (by simp)
    simp only [Correction.Control.succ, Option.map_eq_none_iff] at hn
    exact hn
  all_goals
    simp only [Correction.Control.Ev, Correction.Ev, Correction.rdOrUb, hu, or_false] at hev
  all_goals try first
    | (obtain ⟨_, _, h⟩ := hev; subst h)
    | (obtain ⟨_, _, _, h⟩ := hev; subst h)
  all_goals (try obtain ⟨_, hv⟩ := hrd _ _ rfl)
  all_goals (simp only [Correction.Control.succ] at hn)
  all_goals (try (repeat' split at hn) <;> simp_all)

/-- **The correction lanes stop only at their exit** (`NoUb.RoleStop`), from the open premises
`CorrReads` and `CorrDiv`. -/
theorem roleStop_corr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hr : CorrReads p L X) (hdv : CorrDiv p L X) : NoUb.RoleStop p L X .correction := by
  intro g hg hw k d e he hσ hub hn
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Correction.Control.shape hp hat hin hc hf hub
  refine csucc_none hev hub (fun a bs h => ?_) (fun hs x ⟨md, a, b, c, ok, hk⟩ => ?_) hn
  · obtain ⟨pc, kd⟩ := e
    simp only at h
    subst h
    exact hr g hg hw k d pc a bs he hσ
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    exact hdv g hg hw k d pc md a b c x ok he hσ hs

open TraceScan TraceScan.Corr TraceSched Arith32 in
/-- **The first pass's divisions are defined** for the correction lanes (`CorrDiv`): at the
`tiles` site the lane holds the scan's reference values (`cfits_at`) and receives the chosen
request's tile count (`cexpect`), so the divisors are those of the CTA's work item. -/
theorem corrDiv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : CorrDiv p L X := by
  intro g hg hw k d pc md a b c x ok he hσ hs
  have hub : ∀ f, Kind.shfl md a b c (.bits 32 x) ok ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, -, hev, -⟩ := cfits_at hp hX hI hK hS hg hw hσ (hrb g hg k) he hub
  have hsE : (toE d).site = .tiles false := by simp only [toE, siteE, hs]
  obtain ⟨r, nv', hF, hside, hnv, -⟩ := hF
  have hr0 : r = 0 := by
    simp only [Side, IsRound, IsPost, IsPre, lateOf, hs] at hside; simpa using hside
  have hph : phV d.site = 0 := by rw [hs]; rfl
  have hE := cexpect hp hI hS hg hw he hF (by
      rw [colls_eq, hnv, hr0, hph, hsE]; simp [vo, eLate]) hev
    (fun _ => hrb g hg (k + 1))
  simp only [Fits, hsE] at hF
  obtain ⟨R, n0, v0, hP, ⟨hEnd, htot, hgx, hcur, hge⟩, -, -, -, hB, hpv⟩ := hF
  simp only [Expect, hsE] at hE
  have hx := hE R n0 v0 hP hEnd
  simp only [Value.bits.injEq, true_and] at hx
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨n, hW, -, hntv, hitem, -⟩ := pick_vals hp hc ⟨hEnd, hB, hge⟩
  have hr : sub32 (Epilogue.ctaW L g) (add32 (sub32 (toE d).cur
      (mul32 (toE d).tot (Epilogue.headsW p))) (toE d).pv) =
      W (g / L.block - tilePrefix p n * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv trivial]
  have hcta := cta_eq hp hg
  obtain ⟨hco, h1, h2⟩ := coords_W (d := { toE d with nt := x }) hp
    (coord_of_work hp hW) hr (by rw [hx]; exact hntv)
  have e1 : (Correction.coords p L g { d.scheduler.v.sc with nt := x }).n1 =
      (Epilogue.coords p L g { toE d with nt := x }).n1 := by
    simp only [Correction.coords, Epilogue.coords, hcta]; rfl
  have e2 : (Correction.coords p L g { d.scheduler.v.sc with nt := x }).d1 =
      (Epilogue.coords p L g { toE d with nt := x }).d1 := by
    simp only [Correction.coords, Epilogue.coords, hcta]
  have e3 : (Correction.coords p L g { d.scheduler.v.sc with nt := x }).n2 =
      (Epilogue.coords p L g { toE d with nt := x }).n2 := by
    simp only [Correction.coords, Epilogue.coords, hcta]; rfl
  have e4 : (Correction.coords p L g { d.scheduler.v.sc with nt := x }).d2 =
      (Epilogue.coords p L g { toE d with nt := x }).d2 := by
    simp only [Correction.coords, Epilogue.coords, hcta]; rfl
  have h1' : divOk (Correction.coords p L g { d.scheduler.v.sc with nt := x }).n1
      (Correction.coords p L g { d.scheduler.v.sc with nt := x }).d1 = true := by
    rw [e1, e2, hco]; exact h1
  have h2' : divOk (Correction.coords p L g { d.scheduler.v.sc with nt := x }).n2
      (Correction.coords p L g { d.scheduler.v.sc with nt := x }).d2 = true := by
    rw [e3, e4, hco]; exact h2
  simp only [Correction.afterTiles, h1', h2', ↓reduceIte, ne_eq,
    reduceCtorEq, not_false_eq_true]

/-- **The correction lanes make no undefined behaviour and stop only at their exit**, from the
value machine's strict steps and safe sites, the lanes' inputs (`ValuesCorr.CorrIn`, which make
the value machine follow them), the collective schedule and the read premise `CorrReads`. -/
theorem roleNoUb_corr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L}
    {pr : Nat → Nat → Bool} (hsc : ValuesCorr.Sched p L X S pr)
    (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k, ValuesCorr.CorrIn L X (Thread.tileMap p L) g k)
    (hs : NoUb.CodeStrict p L X .correction) (hsite : NoUb.CodeSite p L X .correction)
    (hr : CorrReads p L X) : NoUb.RoleNoUb p L X .correction := by
  obtain ⟨hI, hK, hS, hrb⟩ := hsc
  refine NoUb.roleNoUb_code hp hX hs hsite (fun g hg hw k c hc => ?_)
    (roleStop_corr hp hX hr (corrDiv hp hX hI hK hS hrb))
  have hwc := TraceCorr.isCorr_of hw
  exact ValuesCorr.code_follows hp hX ht ⟨hI, hK, hS, hrb⟩ hg hwc (hin g hg hwc) k c hc

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.Corr

/-! # The correction lanes' reads (`CorrReads`) -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A read of one input word: a cu_q word or a used-K word of the launch. -/
@[expose] def WordRd (p : Params) (a : Acc) : Prop :=
  ∃ b n, a = Epilogue.wordAcc n ∧
    ((b ≤ p.batch ∧ n = p.cuQBase + 4 * b) ∨ (b < p.batch ∧ n = p.usedKBase + 4 * b))

/-- The bytes of an input-word read rebuild. -/
theorem wordRd_rebuild (hI : InputWords p X) (hK : Corr.InputWordsK p X) {g k pc : Nat}
    {a : Acc} {bs : List (Option Byte)} (hw : WordRd p a)
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) : ∃ v, rebuild 3 bs = .ok v := by
  obtain ⟨b, n, rfl, (⟨hb, rfl⟩ | ⟨hb, rfl⟩)⟩ := hw
  · exact ⟨_, hI g k pc b bs hb he⟩
  · exact ⟨_, hK g k pc b bs hb he⟩

/-- The scheduler's reads (as `epi_read`) are input-word reads. -/
theorem epi_wordRd (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : Fits p L g d ns nv) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hev : Epilogue.Ev p L g d ⟨pc, .rd a bs⟩) : WordRd p a := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  cases hs : d.site <;> simp only [Epilogue.Ev, hs, reduceCtorEq, exists_false,
    or_false] at hev
  case word k' =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, -, -, hL, hrd⟩ := hF
    exact ⟨_, _, rfl, .inl ⟨reqN_le hp hl hrd, rdAddr_eq hp hs hR hL hrd⟩⟩
  case store => simp [Epilogue.isStore] at hev
  case q0 =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Fits, hs] at hF
    obtain ⟨R, bal, hC⟩ := hF
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Kind.rd.injEq] at hk
    refine ⟨i, _, hk.1, .inl ⟨by omega, ?_⟩⟩
    simp only [Epilogue.rdAddr, hs, hi]
    exact addrS_toNat0 hp (by omega)
  case q1 =>
    obtain ⟨bs', hk⟩ := hev
    simp only [Fits, hs] at hF
    obtain ⟨R, bal, hC, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Kind.rd.injEq] at hk
    refine ⟨i + 1, _, hk.1, .inl ⟨hib, ?_⟩⟩
    simp only [Epilogue.rdAddr, hs, hi]
    exact addrS_toNat4 hp hib

private theorem rebuild_scale' {bs : List (Option Byte)} {f : ℝ} (h : Iface.ReadsScale bs f) :
    ∃ v, rebuild 3 bs = .ok v := by
  rcases h with h | ⟨-, h⟩
  · refine ⟨.float .f32 f, ?_⟩
    rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes, FloatFmt.bytes]) rfl
  · refine ⟨.bits 32 (BitVec.ofNat 64 1065353216), ?_⟩
    rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes]) rfl

/-- **The correction lanes' reads rebuild** (`LocalUb.Corr.CorrReads`): the scan's and the
request's reads are input words (`InputWords`, `InputWordsK`), and the statistics reads are the
FP32 / one / `-∞` words of the lanes' inputs (`ValuesCorr.CorrIn`). -/
theorem corrReads_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X)
    (hK : Corr.InputWordsK p X)
    (hS : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k,
      ValuesCorr.CorrIn L X (Thread.tileMap p L) g k) :
    ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction →
      ∀ k (d : Correction.Control.D) pc a bs, X.get (g, k) = some ⟨pc, .rd a bs⟩ →
      V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      ∃ v, rebuild 3 bs = .ok v := by
  intro g hg hr k d pc a bs he hσ
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨hCF, hev, hEvE, -⟩ := Corr.cfits_at hp hX hI hK hS hg hr hσ (hrb g hg k) he hub
  obtain ⟨r, nv', hF, -⟩ := hCF
  obtain ⟨t, ins, o, hat, hin', hc, hf⟩ := Thread.fires hp hX he hub hσ
  rcases TraceCorr.rd_site hev with (⟨k', hs⟩ | hs | hs | hs) | ⟨st, hs⟩
  all_goals try
    (have hs' : (Corr.toE d).site = Corr.siteE d.site := rfl
     rw [hs] at hs'
     simp only [Corr.EvE, hs', Corr.siteE] at hEvE
     exact wordRd_rebuild hI hK (epi_wordRd hp hF hEvE) he)
  · obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hin' hc hf hub (.inr (.inr (.inr hs)))
    have hs0 : (Corr.toE d).site = .ready 0 := by
      rcases d with ⟨site, v, kk⟩; simp only at hs; subst hs; rfl
    obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := Corr.mid_words hp hs0 hF
    have ha := Corr.ukAddr_eq (g := g) hp (by omega) hs (hch.trans hi)
    simp only [Kind.rd.injEq] at hk'
    exact wordRd_rebuild hI hK ⟨i, _, hk'.1, .inr ⟨by omega, ha⟩⟩ he
  · obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_stat hp hat hin' hc hf hub hs
    simp only [Iface.statRd, Kind.rd.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hw : Iface.IsCorr L g := TraceCorr.isCorr_of hr
    obtain ⟨-, h2, -, h4⟩ := hin g hg hw (k + 1)
    rcases hs with hs | hs | hs <;> rw [hs] at he <;>
      simp only [TraceCorrSite.statN] at he
    · obtain ⟨f, hf'⟩ := h2 k (by omega) pc st.val bs st.isLt he
      exact rebuild_scale' hf'
    · obtain ⟨f, hf'⟩ := h2 k (by omega) pc st.val bs st.isLt he
      exact rebuild_scale' hf'
    · obtain ⟨x, hx⟩ := h4 k (by omega) pc st.val bs st.isLt he
      exact ⟨_, hx⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads

/-! # The correction lanes' sites fire no undefined behaviour (`CodeSite`) -/


/-! # No undefined behaviour of single site instructions (scratch C5) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {L : Launch}

/-- A load template that is a read never fires undefined behaviour. -/
theorem noUb_of_read {pc : Nat} {a : Acc} {k : List (Option Byte) → TState} {e : Event}
    {o : Option TState} (hf : Fires pc (.read a k) e o) : ∀ f, e.kind ≠ .ub f := by
  intro f h
  obtain ⟨bs, -, he, -⟩ := hf
  rw [he] at h; cases h

/-- **An aligned weak scalar shared 32-bit load from a 32-bit word register fires no undefined
behaviour.** -/
theorem shared_load_noUb {g pc b bw : Nat} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hw : a.elem.width = 32) (hd : a.regs.length = 1) (hsub : t.sub = 0)
    (hx : t.regs b = some (.bits 32 x))
    (hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat % 4 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  have heff : effAddr L g t .shared b a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat⟩ := by
    simp [effAddr, sharedEffAddr, readReg, hx, readBits, bind, Except.bind, pure, Except.pure]
  rw [heff] at hf
  simp only [hw, hd, hsub] at hf
  generalize hA : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat = A at hf hal
  have ha : elemAcc ⟨.shared, g / L.block, A⟩ (32 / 8) 1 0 =
      .ok { loc := ⟨.shared, g / L.block, A⟩, size := 4 } := by
    simp [elemAcc, hal, Loc.at, pure, Except.pure]
  simp only [ha] at hf
  exact noUb_of_read hf

/-- **An aligned weak scalar global 32-bit load from a 64-bit register fires no undefined
behaviour.** -/
theorem global_load_noUb {g pc b bw : Nat} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {y : BitVec 64}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .global)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hw : a.elem.width = 32) (hd : a.regs.length = 1) (hsub : t.sub = 0)
    (hx : t.regs b = some (.bits 64 y)) (hal : (y + BitVec.ofInt 64 a.addr.off).toNat % 4 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  have hrb : readBits L g t 64 (.reg b) = .ok y := by
    simp only [readBits, readReg, hx, bind, Except.bind, pure, Except.pure, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := BitVec.isLt y
    omega
  have heff : effAddr L g t .global b a.addr.off =
      .ok ⟨.global, 0, (y + BitVec.ofInt 64 a.addr.off).toNat⟩ := by
    simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
  rw [heff] at hf
  simp only [hw, hd, hsub] at hf
  generalize (y + BitVec.ofInt 64 a.addr.off).toNat = A at hf hal
  have ha : elemAcc ⟨.global, 0, A⟩ (32 / 8) 1 0 =
      .ok { loc := ⟨.global, 0, A⟩, size := 4 } := by
    simp [elemAcc, hal, Loc.at, pure, Except.pure]
  simp only [ha] at hf
  exact noUb_of_read hf

/-- **An aligned weak 32-bit store whose source value stores fires no undefined behaviour.** -/
theorem store_noUb {g pc b bw : Nat} {sp : Space} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {loc : Loc} {op : Opnd} {v : Value}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hw : a.elem.width = 32) (hloc : effAddr L g t sp b a.addr.off = .ok loc)
    (hal : loc.addr % (4 * a.srcs.length) = 0) (hsrc : a.srcs[t.sub]? = some op)
    (hv : (readValue L g t 32 op >>= storeValue 32) = .ok v)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
  simp only [storeTmpl, hloc, hw, bind, Except.bind] at hf
  have ha : elemAcc loc (32 / 8) a.srcs.length t.sub =
      .ok { loc := loc.at (4 * t.sub), size := 4, elem := t.sub } := by
    have h4 : (32 / 8 : Nat) = 4 := rfl
    simp only [elemAcc, h4, hal, OfNat.ofNat_ne_zero, ne_eq, not_true_eq_false, or_self,
      ↓reduceIte, pure, Except.pure]
  simp only [ha, hsrc] at hf
  simp only [bind, Except.bind] at hv
  simp only [hv, Fires] at hf
  intro f h
  rw [hf.1] at h; cases h

/-- **A `tcgen05.ld.32x32b` without the implicit wait whose address is a lane-window address fires
no undefined behaviour.** -/
theorem tcLd_noWait_noUb {g pc ta : Nat} {ds : List Nat} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false) (hr : t.regs ta = some (.bits 32 x))
    (hb : L.block % 32 = 0) (hcnt : TcShape.s32x32b.countOk ds.length = true)
    (hok : tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none (by intro s h; cases h)] at hf
  simp only [ofExec, TraceCorrSite.readBits_w32 hr, hb, hcnt, hok, bind, Except.bind, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  intro f h
  simp only [Fires] at hf
  obtain ⟨vals, -, he, -⟩ := hf
  rw [he] at h; cases h

/-- **A `tcgen05.ld.32x32b` with the implicit wait (sub-step 0) at a lane-window address fires no
undefined behaviour.** -/
theorem tcLd_wait0_noUb {g pc ta : Nat} {ds : List Nat} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hs : t.sub = 0)
    (hr : t.regs ta = some (.bits 32 x))
    (hb : L.block % 32 = 0) (hcnt : TcShape.s32x32b.countOk ds.length = true)
    (hok : tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  rw [tc_ld_load_tmpl hw hs, tcTmpl_tcLd_none (by intro s h; cases h)] at hf
  simp only [ofExec, TraceCorrSite.readBits_w32 hr, hb, hcnt, hok, bind, Except.bind, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  intro f h
  simp only [Tmpl.thenWaitLd, Fires] at hf
  obtain ⟨vals, -, he, -⟩ := hf
  rw [he] at h; cases h

/-- **A `tcgen05.st.32x32b` without a wait hook at a lane-window address whose operands are
4-byte values fires no undefined behaviour.** -/
theorem tcSt_noUb {g pc ta : Nat} {ss : List Opnd} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64} {vals : List Value}
    (hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false) (hr : t.regs ta = some (.bits 32 x))
    (hb : L.block % 32 = 0) (hcnt : TcShape.s32x32b.countOk ss.length = true)
    (hok : tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true)
    (hvs : ss.mapM (readValue L g t 32) = .ok vals) (h4 : vals.all (·.bytes = 4) = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  simp only [tcTmpl, ofExec, TraceCorrSite.readBits_w32 hr, hb, hcnt, hok, hvs, h4, bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  intro f h
  simp only [Fires] at hf
  rw [hf.1] at h; cases h

/-- **`tcgen05.wait::st` fires no undefined behaviour** (the block is a multiple of 32). -/
theorem tcWaitSt_noUb {g pc : Nat} {t : TState} {e : Event} {o : Option TState}
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
  intro f h
  rw [hf.1] at h; cases h

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 Cert

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0}

private theorem statRegs' {g : Nat} {d : Control.D} {t : TState}
    (h : TileRegs p L g d.v t) : t.regs 1627 = some (.bits 32 (statW L g)) := by
  have h' := h.2.2.2.2.2.1
  rwa [show dstRegAt 7936 = 1627 by kernel_rfl] at h'

/-- **A statistics read site fires no undefined behaviour** at a concrete state of the site. -/
theorem stat_noUb (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {st : Fin 2}
    (hs : d.site = .rscale st ∨ d.site = .fsum st ∨ d.site = .fmax st) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub
  have hk : k = 0 := by
    rcases hinv with h | h
    · exact h
    · rcases hs with rfl | rfl | rfl <;> exact h.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  have hal : ∀ (off : Int) (n : Nat), off = (n : Int) → n < 4096 → n % 4 = 0 →
      (truncBits 32 (truncBits 32 (statW L g) + BitVec.ofInt 64 off)).toNat % 4 = 0 := by
    intro off n hoff ho h4
    rw [hoff, TraceCorrSite.statW_addr hp g n ho]
    have := hp.shared.1
    omega
  rcases hs with rfl | rfl | rfl <;> fin_cases st <;> have hx := statRegs' hsr.2.1
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 368 (by norm_num) (by norm_num) (by norm_num)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 880 (by norm_num) (by norm_num) (by norm_num)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 368 (by norm_num) (by norm_num) (by norm_num)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 880 (by norm_num) (by norm_num) (by norm_num)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 1392 (by norm_num) (by norm_num) (by norm_num)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
    exact shared_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (hal _ 1904 (by norm_num) (by norm_num) (by norm_num)) hf

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0}

private theorem al_add {a b : BitVec 64} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a + b).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem al_trunc {x : BitVec 64} (h : x.toNat % 4 = 0) (w : Nat) (hw : 2 ≤ w) :
    (truncBits w x).toNat % 4 = 0 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  have h4 : 4 ∣ 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
    exact ⟨2 ^ k, by rw [pow_add]; ring⟩
  have h64 : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, by norm_num⟩
  rw [Nat.mod_mod_of_dvd _ h64, Nat.mod_mod_of_dvd _ h4]; exact h

private theorem al_ofNat {n : Nat} (h : n % 4 = 0) : (BitVec.ofNat 64 n).toNat % 4 = 0 := by
  simp only [BitVec.toNat_ofNat]; omega

private theorem al_ofInt4 (z : Int) : (BitVec.ofInt 64 (z * 4)).toNat % 4 = 0 := by
  simp only [BitVec.toNat_ofInt]
  omega

private theorem addrU_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) :
    (TraceCorrSite.vb64 (addrU base i)).toNat % 4 = 0 := by
  simp only [TraceCorrSite.vb64]
  refine al_trunc (al_add (al_trunc (al_ofNat hb) 64 (by omega))
    (al_trunc (al_ofNat ?_) 64 (by omega))) 64 (by omega)
  have : (i32 4).toNat = 4 := by decide
  rw [this]; omega

private theorem addrS_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) :
    (TraceCorrSite.vb64 (addrS base i)).toNat % 4 = 0 := by
  simp only [TraceCorrSite.vb64]
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  refine al_trunc (al_add (al_trunc (al_ofNat hb) 64 (by omega))
    (al_trunc (al_trunc ?_ _ (by omega)) 64 (by omega))) 64 (by omega)
  rw [h4]; exact al_ofInt4 _

private theorem regU_al {t : TState} {r base : Nat} {i : BitVec 64}
    (hx : t.regs r = some (addrU base i)) (hb : base % 4 = 0) :
    ∃ y, t.regs r = some (.bits 64 y) ∧ y.toNat % 4 = 0 :=
  ⟨_, hx, addrU_al hb i⟩

private theorem regS_al {t : TState} {r base : Nat} {i : BitVec 64}
    (hx : t.regs r = some (addrS base i)) (hb : base % 4 = 0) :
    ∃ y, t.regs r = some (.bits 64 y) ∧ y.toNat % 4 = 0 :=
  ⟨_, hx, addrS_al hb i⟩

private theorem al_off0 {y : BitVec 64} (h : y.toNat % 4 = 0) :
    (y + BitVec.ofInt 64 0).toNat % 4 = 0 := al_add h (by decide)

private theorem al_off4 {y : BitVec 64} (h : y.toNat % 4 = 0) :
    (y + BitVec.ofInt 64 4).toNat % 4 = 0 := al_add h (by decide)

/-- **A scheduler or request read site fires no undefined behaviour** (its address is a
`cu_seqlens_q` or used-K word, 4-aligned). -/
theorem scan_noUb (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub
  have hk : k = 0 := by
    rcases hinv with h | h
    · exact h
    · rcases hs with ⟨_, rfl⟩ | rfl | rfl | rfl <;> exact h.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  obtain ⟨-, -, -, -, -, -, -, -, hq, hu, -, -⟩ := hp.alignment
  rcases hs with ⟨sc, rfl⟩ | rfl | rfl | rfl
  · cases sc
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_87)
      have hx := hsr.2.2
      rw [show dstRegAt 7760 = 8988 by kernel_rfl] at hx
      obtain ⟨y, hy, hal⟩ := regU_al hx hq
      refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
      exact al_off0 hal
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_88)
      have hx := hsr.2.2.2.2.2.2.2.2.2
      rw [show dstRegAt 7820 = 8990 by kernel_rfl] at hx
      obtain ⟨y, hy, hal⟩ := regS_al hx hq
      refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
      exact al_off0 hal
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_98)
      have hx := hsr.2.2.2.2.2
      rw [show dstRegAt 9088 = 9531 by kernel_rfl] at hx
      obtain ⟨y, hy, hal⟩ := regU_al hx hq
      refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
      exact al_off0 hal
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_99)
      have hx := hsr.2.2.2.2.2.2.2.2.2
      rw [show dstRegAt 9143 = 9533 by kernel_rfl] at hx
      obtain ⟨y, hy, hal⟩ := regS_al hx hq
      refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
      exact al_off0 hal
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_89)
    have hx := hsr.2.2.2
    rw [show dstRegAt 7954 = 8992 by kernel_rfl] at hx
    obtain ⟨y, hy, hal⟩ := regS_al hx hq
    refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
    exact al_off0 hal
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_90)
    have hx := hsr.2.2.2.1
    rw [show dstRegAt 7954 = 8992 by kernel_rfl] at hx
    obtain ⟨y, hy, hal⟩ := regS_al hx hq
    refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
    exact al_off4 hal
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_91)
    have hx := hsr.2.2.2.2
    rw [show dstRegAt 7958 = 8993 by kernel_rfl] at hx
    obtain ⟨y, hy, hal⟩ := regS_al hx hu
    refine global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hy ?_ hf
    exact al_off0 hal

/-- The correction sites whose instruction may fire undefined behaviour from a concrete state
and are not closed here (accumulator loads/stores, final stores). -/
@[expose] def RestSite : Site → Prop
  | .rld _ _ | .fld _ _ | .rldw _ _ | .rst _ _ | .fst _ _ _ | .lse _ => True
  | _ => False

/-- **The open site obligations**: the `RestSite` instructions fire no undefined behaviour from
a concrete state of a followed correction state. -/
@[expose] def RestSites (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction →
    ∀ k (d : Correction.D) e t o ins,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
    Data.AtD p L g d t → (Data.code p L g).inv d →
    kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
    RestSite d.site → ∀ f, e.kind ≠ .ub f

private theorem rScalePred_eq : rScalePredAt 0 = 731 ∧ rScalePredAt 1 = 733 := by
  constructor <;> decide +kernel

/-- **`CodeSite` for the correction lanes**, from the open site obligations (`RestSites`). -/
theorem codeSite_corr (hp : Pre p L m) {X : Execution} (hrest : RestSites p L X) :
    LocalUb.NoUb.CodeSite p L X .correction := by
  intro g hg hw k d e t o ins he hs hat hinv hc hf
  change Data.AtD p L g d t at hat
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o at hf
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  by_cases hr : RestSite d.site
  · exact hrest g hg hw k d e t o ins he hs hat hinv hc hf hr
  obtain ⟨s, v, kk⟩ := d
  cases s with
  | rvote st =>
    have hpred : t.regs (rScalePredAt st) =
        some (.pred (Assumption.erealCompare .lt ((sOf v st).real : EReal) (1 : ℝ))) :=
      hat.2.2
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_9)
      exact Control.rvote_noUb hb32 (by simpa [rScalePred_eq.1] using hpred) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_10)
      exact Control.rvote_noUb hb32 (by simpa [rScalePred_eq.2] using hpred) hf
  | word sc => exact scan_noUb hp hat.1 hinv hc hf (.inl ⟨sc, rfl⟩)
  | q0 => exact scan_noUb hp hat.1 hinv hc hf (.inr (.inl rfl))
  | q1 => exact scan_noUb hp hat.1 hinv hc hf (.inr (.inr (.inl rfl)))
  | uk => exact scan_noUb hp hat.1 hinv hc hf (.inr (.inr (.inr rfl)))
  | rscale st => exact stat_noUb hp hat.1 hinv hc hf (.inl rfl)
  | fsum st => exact stat_noUb hp hat.1 hinv hc hf (.inr (.inl rfl))
  | fmax st => exact stat_noUb hp hat.1 hinv hc hf (.inr (.inr rfl))
  | rwait st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_tc_61)
      exact tcWaitSt_noUb hb32 hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_tc_78)
      exact tcWaitSt_noUb hb32 hf
  | barEnd late =>
    have hid : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := readBits_imm (by decide)
    have hn : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) :=
      readBits_imm (by decide)
    have hb := V5.site_bar_arrive hc Shard6.code_bar_21 hid (by decide) hn (by decide)
      (by decide) hf
    intro f hu
    rw [hb.1] at hu
    cases hu
  | _ =>
    have hev := Control.shape_noUb hp hat.1 hinv hc hf (fun _ h => by cases h)
    intro f hu
    simp only [RestSite] at hr
    simp_all [Control.Ev, Correction.Ev, Control.erase, Control.D.scheduler]

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb

/-! ## The accumulator loads and stores, final stores and LSE stores (`RestSites`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.TraceCorrSite

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0}

private def sAtR (pc : Nat) : Option Instr := shardInstr Shard6.shardCode Shard6.basePc pc

private theorem sAtR_kernel {pc : Nat} {ins : Instr} (h : sAtR pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok h

private def rldCk (st : Fin 2) (c : Fin 8) : Bool :=
  match sAtR (Site.rld st c).pc with
  | some ⟨none, .tcLd ds ta .s32x32b none⟩ =>
    Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) && ds.length == 16 && ta == rldReg st c
  | _ => false

private theorem rldCk_all : ∀ (st : Fin 2) (c : Fin 8), rldCk st c = true := by
  decide +kernel

private theorem rld_code' (st : Fin 2) (c : Fin 8) :
    ∃ ds, kernel.code[(Site.rld st c).pc]? = some ⟨none, .tcLd ds (rldReg st c) .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) = true ∧ ds.length = 16 := by
  have hck := rldCk_all st c
  unfold rldCk at hck
  split at hck
  · next ds ta h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨hw, hl⟩, rfl⟩ := hck
    exact ⟨ds, sAtR_kernel h, hw, hl⟩
  · cases hck

private def rstCk (st : Fin 2) (c : Fin 8) : Bool :=
  match sAtR (Site.rst st c).pc with
  | some ⟨none, .tcSt ta ss .s32x32b⟩ =>
    !(Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc)) && ta == rldReg st c &&
      ss == (List.range 16).map (fun i => Opnd.reg (tcSrcRegAt (rstPc st c) i))
  | _ => false

private theorem rstCk_all : ∀ (st : Fin 2) (c : Fin 8), rstCk st c = true := by
  decide +kernel

private theorem rst_code' (st : Fin 2) (c : Fin 8) :
    kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt (rldReg st c)
      ((List.range 16).map (fun i => Opnd.reg (tcSrcRegAt (rstPc st c) i))) .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false := by
  have hck := rstCk_all st c
  unfold rstCk at hck
  split at hck
  · next ta ss h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hck
    obtain ⟨⟨hw, rfl⟩, rfl⟩ := hck
    exact ⟨sAtR_kernel h, hw⟩
  · cases hck

private def fldCk (st : Fin 2) (j : Fin 16) : Bool :=
  match sAtR (Site.fld st j).pc with
  | some ⟨none, .tcLd ds ta .s32x32b none⟩ =>
    !(Assumptions.all.any (·.tcLdWait (Site.fld st j).pc)) && ds.length == 8 &&
      ta == fldReg st j
  | _ => false

private theorem fldCk_all : ∀ (st : Fin 2) (j : Fin 16), fldCk st j = true := by
  decide +kernel

private theorem fld_code' (st : Fin 2) (j : Fin 16) :
    ∃ ds, kernel.code[(Site.fld st j).pc]? = some ⟨none, .tcLd ds (fldReg st j) .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.fld st j).pc) = false ∧ ds.length = 8 := by
  have hck := fldCk_all st j
  unfold fldCk at hck
  split at hck
  · next ds ta h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hck
    obtain ⟨⟨hw, hl⟩, rfl⟩ := hck
    exact ⟨ds, sAtR_kernel h, hw, hl⟩
  · cases hck

private def fstCk (st : Fin 2) (j : Fin 16) (h : Fin 2) : Bool :=
  match sAtR (Site.fst st j h).pc with
  | some ⟨none, .mem a⟩ =>
    decide (a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.elem.width = 32) &&
      a.addr.base == .reg (fstBaseReg st j h) 32 &&
      a.addr.off == ((16384 * (j.val / 4) : Nat) : Int) &&
      a.srcs == (List.range 4).map (fun i => Opnd.reg (memSrcRegAt (Site.fst st j h).pc i))
  | _ => false

private theorem fstCk_all : ∀ (st : Fin 2) (j : Fin 16) (h : Fin 2), fstCk st j h = true := by
  decide +kernel

private theorem fst_code' (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    ∃ a : MemAccess, kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩ ∧
      a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.elem.width = 32 ∧ a.addr.base = .reg (fstBaseReg st j h) 32 ∧
      a.addr.off = ((16384 * (j.val / 4) : Nat) : Int) ∧
      a.srcs = (List.range 4).map (fun i => Opnd.reg (memSrcRegAt (Site.fst st j h).pc i)) := by
  have hck := fstCk_all st j h
  unfold fstCk at hck
  split at hck
  · next a hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩ := hck
    exact ⟨a, sAtR_kernel hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases hck

/-- A TMEM address with the lane field of the lane's quarter (column `col`) is in the warp's
lane window. -/
private theorem addr_ok (hp : Pre p L m) {g A : Nat}
    (hA : A / 2 ^ 16 = 32 * (g % 512 % 128 / 32)) :
    tcDataAddressOk L g .s32x32b A = true := by
  have hb := hp.block
  simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, TcShape.lanes, hb, hA,
    Bool.true_and, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  exact ⟨by decide, .inr ⟨by omega, by omega⟩⟩

private theorem rld_reg_val' {g : Nat} {v : Control.V} {trip : BitVec 64} {t : TState}
    (hT : TileRegs p L g v t) (hR : RoundRegs L g trip t) (st : Fin 2) (c : Fin 8) :
    t.regs (rldReg st c) = some (.bits 32 (rldAddrW L g st c)) := by
  fin_cases st <;> fin_cases c
  · have h := hT.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 7940 = 1629 by kernel_rfl] at h
  · have h := hR.1
    rwa [show dstRegAt 7991 = 1637 by kernel_rfl] at h
  · have h := hR.2.1
    rwa [show dstRegAt 7992 = 1638 by kernel_rfl] at h
  · have h := hR.2.2.1
    rwa [show dstRegAt 7993 = 1639 by kernel_rfl] at h
  · have h := hR.2.2.2.1
    rwa [show dstRegAt 7994 = 1640 by kernel_rfl] at h
  · have h := hR.2.2.2.2.1
    rwa [show dstRegAt 7995 = 1641 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.1
    rwa [show dstRegAt 7996 = 1642 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.1
    rwa [show dstRegAt 7997 = 1643 by kernel_rfl] at h
  · have h := hT.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 7949 = 1633 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 7998 = 1644 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 7999 = 1645 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 8000 = 1646 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 8001 = 1647 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 8002 = 1648 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 8003 = 1649 by kernel_rfl] at h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 8004 = 1650 by kernel_rfl] at h

private theorem fld_reg_val' {g : Nat} {v : Control.V} {t : TState} {st : Fin 2} {j : Fin 16}
    {b : Bool} (hT : TileRegs p L g v t) (hF : FinalChunkAddrs L g st j b t) :
    t.regs (fldReg st j) = some (.bits 32 (fldAddrW L g st j)) := by
  unfold fldReg fldAddrW
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have h1 := hT.2.2.2.2.2.2.2.1
    have h2 := hT.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7940 = 1629 by kernel_rfl] at h1
    rw [show dstRegAt 7949 = 1633 by kernel_rfl] at h2
    split_ifs
    · exact h1
    · exact h2
  · simp only [h0, ↓reduceIte]
    have h := hF.1 (by omega)
    fin_cases st
    · simpa using h
    · simpa using h

private theorem fst_srcs' {g : Nat} {v : V} {t : TState} {st : Fin 2} {j : Fin 16} {h : Fin 2}
    {k : Fin 4} (hd : DataAt p L g ⟨.fst st j h, v, k⟩ t) (i : Nat) (hi : i < 4) :
    ∃ x : ℝ, t.regs (memSrcRegAt (Site.fst st j h).pc i) = some (fv x) := by
  fin_cases st <;> fin_cases h
  · obtain ⟨-, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h3⟩
  · obtain ⟨-, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h3⟩
  · obtain ⟨-, -, -, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h3⟩
  · obtain ⟨-, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h3⟩

private theorem readStore_fv {g : Nat} {t : TState} {r : Nat} {x : ℝ}
    (h : t.regs r = some (fv x)) :
    (readValue L g t 32 (.reg r) >>= storeValue 32) = .ok (fv x) := by
  have hsv : storeValue 32 (fv x) = .ok (fv x) := storeValue_of_bytes rfl
  simp only [readValue, readReg, h, bind, Except.bind, pure, Except.pure, hsv]

private theorem tr64_al (z : BitVec 64) (h : z.toNat % 4 = 0) : (truncBits 64 z).toNat % 4 = 0 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem shl2_al (z : BitVec 64) : (z <<< 2).toNat % 4 = 0 := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem add_al {a b : BitVec 64} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a + b).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

/-- The LSE address of a row is 4-aligned. -/
private theorem lseAddr_al (hp : Pre p L m) (g : Nat) (v : V) (h : Nat) :
    (lseAddr p L g v + BitVec.ofInt 64 (512 * h : Nat)).toNat % 4 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hl⟩ := hp.alignment
  refine add_al ?_ (by simp only [BitVec.toNat_ofInt]; push_cast; omega)
  unfold lseAddr
  simp only [show ¬ (2 ≥ 64) from by omega, ↓reduceIte]
  repeat (any_goals (first | apply tr64_al | apply add_al | apply shl2_al))
  all_goals (simp only [BitVec.toNat_ofNat]; omega)

/-- **The accumulator, final and LSE sites fire no undefined behaviour** (`RestSites`). -/
theorem restSites (hp : Pre p L m) {X : Execution} : RestSites p L X := by
  intro g hg hw k d e t o ins he hs hat hinv hc hf hr
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨hctl, hdat⟩ := hat
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hctl
  obtain ⟨s, v, kk⟩ := d
  cases s <;> simp only [RestSite] at hr
  case rld st c =>
    have hk : kk = 0 := hinv.elim id False.elim
    subst hk
    obtain ⟨ds, hcode, hwt, hl⟩ := rld_code' st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    refine tcLd_wait0_noUb (hpc ▸ hwt) hsub (rld_reg_val' hsr.2.1 hsr.2.2.1 st c) hb32
      (by rw [hl]; decide) ?_ hf
    rw [rldAddr_toNat hp]
    exact addr_ok hp (by have := st.isLt; have := c.isLt; omega)
  case rldw st c =>
    obtain ⟨ds, hcode, hwt, hl⟩ := rld_code' st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    by_cases hz : t.sub = 0
    · refine tcLd_wait0_noUb (hpc ▸ hwt) hz (rld_reg_val' hsr.2.1 hsr.2.2.1 st c) hb32
        (by rw [hl]; decide) ?_ hf
      rw [rldAddr_toNat hp]
      exact addr_ok hp (by have := st.isLt; have := c.isLt; omega)
    · rw [tc_ld_wait_tmpl (hpc ▸ hwt) hz] at hf
      intro f hu
      rw [hf.1] at hu
      cases hu
  case rst st c =>
    obtain ⟨hcode, hwt⟩ := rst_code' st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hregs : ∀ i < 16, t.regs (tcSrcRegAt (rstPc st c) i) =
        some (fv ((sOf v st).mul (v.xs i))) := by
      intro i hi
      obtain ⟨-, -, hrs⟩ := hdat
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have := (hrs ⟨j, by omega⟩).1
        simpa [two_mul] using this
      · exact (hrs ⟨j, by omega⟩).2
    refine tcSt_noUb (hpc ▸ hwt) (rld_reg_val' hsr.2.1 hsr.2.2.1 st c) hb32
      (by rw [List.length_map, List.length_range]; decide) ?_
      (mapM_regs (L := L) (g := g) _ _ hregs) (by simp [fv, Value.bytes, FloatFmt.bytes]) hf
    rw [rldAddr_toNat hp]
    exact addr_ok hp (by have := st.isLt; have := c.isLt; omega)
  case fld st j =>
    obtain ⟨ds, hcode, hwt, hl⟩ := fld_code' st j
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    refine tcLd_noWait_noUb (hpc ▸ hwt) (fld_reg_val' hsr.2.1 hsr.2.2.2.2.2.2.2) hb32
      (by rw [hl]; decide) ?_ hf
    rw [fldAddr_toNat hp]
    exact addr_ok hp (by have := st.isLt; have := j.isLt; omega)
  case fst st j h =>
    obtain ⟨a, hcode, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fst_code' st j h
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨x, hx, hcol⟩ := fst_base hp hsr.2.2.1 hsr.2.2.2.2.2.2.2
    have hloc : effAddr L g t .shared (fstBaseReg st j h) a.addr.off =
        .ok ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x +
          BitVec.ofInt 64 a.addr.off)).toNat⟩ := by
      simp [effAddr, sharedEffAddr, readReg, hx, readBits, bind, Except.bind, pure, Except.pure]
    have hsub' : t.sub = kk.val := hsub
    obtain ⟨y, hy⟩ := fst_srcs' hdat kk.val kk.isLt
    refine store_noUb h1 h2 h6 h3 h4 h5 hloc ?_ (op := .reg (memSrcRegAt (Site.fst st j h).pc
      kk.val)) ?_ (readStore_fv hy) hf
    · rw [h8, List.length_map, List.length_range, h7]
      unfold Col at hcol
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
      push_cast
      omega
    · rw [hsub', h8, List.getElem?_map, List.getElem?_range kk.isLt, Option.map_some]
  case lse h =>
    have hk : kk = 0 := hinv.elim id False.elim
    subst hk
    have hsub0 : t.sub = 0 := hsub
    have hreg := hsr.2.2.2.1
    rw [show dstRegAt 9071 = 7491 by kernel_rfl,
      show lseAddr p L g (Control.erase ⟨.lse h, v, 0⟩).v.scheduler = lseAddr p L g v from rfl]
      at hreg
    have hrb : readBits L g t 64 (.reg 7491) = .ok (lseAddr p L g v) := by
      simp only [readBits, readReg, hreg, bind, Except.bind, pure, Except.pure, truncBits]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := BitVec.isLt (lseAddr p L g v)
      omega
    have hsv : ∀ a b, storeValue 32 (lseSel p a b) = .ok (lseSel p a b) :=
      fun a b => storeValue_of_bytes (by rw [lseSel_bytes])
    fin_cases h
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
      have hloc : effAddr L g t .global 7491 0 = .ok ⟨.global, 0,
          (lseAddr p L g v + BitVec.ofInt 64 0).toNat⟩ := by
        simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
      have hd := hdat.1
      rw [show dstRegAt 9064 = 1655 by kernel_rfl] at hd
      refine store_noUb (v := lseSel p v.rs0 v.rm0) rfl rfl rfl rfl rfl rfl hloc ?_
        (by rw [hsub0]; rfl) ?_ hf
      · simpa using lseAddr_al hp g v 0
      · simp only [readValue, readReg, hd, bind, Except.bind, pure, Except.pure, hsv]
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
      have hloc : effAddr L g t .global 7491 512 = .ok ⟨.global, 0,
          (lseAddr p L g v + BitVec.ofInt 64 512).toNat⟩ := by
        simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
      have hd : t.regs (dstRegAt 9078) = some (lseSel p v.rs1 v.rm1) := hdat
      rw [show dstRegAt 9078 = 1656 by kernel_rfl] at hd
      refine store_noUb (v := lseSel p v.rs1 v.rm1) rfl rfl rfl rfl rfl rfl hloc ?_
        (by rw [hsub0]; rfl) ?_ hf
      · simpa using lseAddr_al hp g v 1
      · simp only [readValue, readReg, hd, bind, Except.bind, pure, Except.pure, hsv]

/-- **`CodeSite` for the correction lanes.** -/
theorem codeSite_corr' (hp : Pre p L m) {X : Execution} :
    LocalUb.NoUb.CodeSite p L X .correction :=
  codeSite_corr hp (restSites hp)

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrSiteNoUb
