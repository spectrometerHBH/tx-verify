-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSched
import Kernels.TmlFa4Fwd.Assumptions.Transparency

public section

/-! # The thread facts (`Ref/Facts.lean`)

Assembles `Iface.RingFacts` and `Iface.SchedFacts` from the startup's rows (`Ref/TraceStart.lean`)
and one `Thread.RoleRows` per role (`Ref/Trace{Loader,Mma,Soft,Corr,Epi}.lean`), and the whole
`Iface.ThreadFacts` from those and the role bundles.

Every event that is not undefined behaviour fires at a startup state or at a state of the role of
its thread's warp (`Thread.start_or_role`, under tracking); `dispatch` names the role's rows. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Facts
open PTX PTX.V5 PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.TraceStart

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The rows of the five roles** (the loader's for both of its warps). -/
structure RoleFacts (p : Params) (L : Launch) (X : Execution) : Prop where
  ld : ∀ b, RoleRows L X (fun g k => InRole p L X g k (.loader b))
  mma : RoleRows L X (fun g k => InRole p L X g k .mma)
  soft : RoleRows L X (fun g k => InRole p L X g k .softmax)
  corr : RoleRows L X (fun g k => InRole p L X g k .correction)
  epi : RoleRows L X (fun g k => InRole p L X g k .epilogue)

private theorem warp_lt (hp : Pre p L m) (g : Nat) : Thread.warp L g < 16 := by
  have hb := hp.block
  have := Nat.mod_lt g (show 0 < L.block by omega)
  unfold Thread.warp; omega

/-- The rows of the role of a thread's warp. -/
theorem rows_of (hp : Pre p L m) (hr : RoleFacts p L X) (g : Nat) :
    RoleRows L X (fun g' k => InRole p L X g' k (Role.ofWarp (Thread.warp L g))) := by
  have hw := warp_lt hp g
  unfold Role.ofWarp
  split_ifs
  · exact hr.soft
  · exact hr.corr
  · exact hr.mma
  · exact hr.epi
  · exact hr.ld false
  · exact hr.ld true
  · omega

/-- **Where an event fires**: at a startup state, or at a state of its warp's role, whose rows
apply. -/
theorem dispatch (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    InStart p L X g k ∨ InRole p L X g k (Role.ofWarp (Thread.warp L g)) :=
  start_or_role hp hX ht he hub

/-- A startup event of a given kind that the startup never makes. -/
private theorem start_absurd {g k : Nat} {e : Event} (hs : StartKind L X g k e) {K : Kind}
    (hk : e.kind = K)
    (hK : (∀ md a b c r o, K ≠ .shfl md a b c r o) ∧ (∀ inst ld, K ≠ .elect 4294967295 inst ld) ∧
      (∀ ml c, K ≠ .mbInit ml c) ∧ K ≠ .fenceMbarInit ∧ K ≠ .bar barStart none .sync) : False := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  rcases hs with ⟨md, a, b, c, r, o, h⟩ | ⟨inst, ld, h⟩ | ⟨n, h, -⟩ | h | h <;> rw [hk] at h
  · exact h1 _ _ _ _ _ _ h
  · exact h2 _ _ h
  · exact h3 _ _ h
  · exact h4 h
  · exact h5 h

/-- Discharges the side conditions of `start_absurd` for a constructor other than the five. -/
macro "kinds" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro h <;> cases h))

/-! ## The mbarrier facts -/

private theorem ub_of {e : Event} {K : Kind} (hk : e.kind = K) (hK : ∀ f, K ≠ .ub f) :
    ∀ f, e.kind ≠ .ub f := fun f h => hK f (hk ▸ h)


section Ring

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : Frame.Tracked (ctl p L) X) (hr : RoleFacts p L X)
include hp hX ht hr

/-- **The mbarrier facts of every thread.** -/
theorem ringFacts : RingFacts L X where
  own := by
    intro g k e ml hg he hm
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    rcases dispatch hp hX ht he hub with hs | hq
    · rcases start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;> rw [h] at hm <;>
        simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
      exact ⟨initMb n, hm.symm⟩
    · exact (rows_of hp hr g).own hg hq he hm
  after_bar0 := by
    intro g k e ml hg he hm hni
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    rcases dispatch hp hX ht he hub with hs | ⟨-, d, hσ⟩
    · exfalso
      rcases start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;> rw [h] at hm hni <;>
        simp only [namedMbar, reduceCtorEq] at hm
      exact hni _ _ rfl
    · obtain ⟨j, hj, pc, hb⟩ := bar0_before hp hX he hσ
      exact ⟨j, hj, pc, none, hb⟩
  wait := by
    intro g k e b par ok acq sc hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).wait hg hq he hk
  arrive := by
    intro g k e b tx c rel sc hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).arrive hg hq he hk
  commit := by
    intro g k e sp hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).commit hg hq he hk
  issue := by
    intro g k e a sp hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).issue hg hq he hk
  arriveOn := by
    intro g k e ml noinc hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).arriveOn hg hq he hk
  init := by
    intro g k e ml c hg he hk
    have hub := ub_of hk fun _ h => by cases h
    rcases dispatch hp hX ht he hub with hs | hq
    · rcases start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, hw, hwon⟩ | h | h <;> rw [h] at hk <;>
        simp only [reduceCtorEq, Kind.mbInit.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hw, hwon, initMb n, initMb_mem n, rfl, initCnt_count n⟩
    · exact ((rows_of hp hr g).no_init hg hq he hk).elim
  init_once := by
    intro g j k e f ml c c' hg hj hk he hf
    have hube := ub_of he fun _ h => by cases h
    have hubf := ub_of hf fun _ h => by cases h
    rcases dispatch hp hX ht hj hube with hsj | hqj
    · rcases dispatch hp hX ht hk hubf with hsk | hqk
      · exact TraceStart.init_once hp hX hg hj hk he hf hsj hsk
      · exact ((rows_of hp hr g).no_init hg hqk hk hf).elim
    · exact ((rows_of hp hr g).no_init hg hqj hj he).elim
  init_all := by
    intro g k pc cnt hg hw0 he
    have hub : ∀ f, (Event.mk pc (.bar barStart cnt .sync)).kind ≠ .ub f :=
      fun f h => by cases h
    rcases dispatch hp hX ht he hub with hs | hq
    · obtain ⟨j, hj, pc', inst, ld, hel, hall⟩ := TraceStart.init_all hp hX hg hw0 he hs
      refine ⟨j, hj, pc', inst, ld, hel, fun hld b hb => ?_⟩
      obtain ⟨n, rfl⟩ := mem_initMb b hb
      rw [← initCnt_count n]
      exact hall hld n
    · exact ((rows_of hp hr g).no_bar0 hg hq he rfl).elim
  no_inval := by
    intro g k e ml hg he hk
    have hub := ub_of hk fun _ h => by cases h
    rcases dispatch hp hX ht he hub with hs | hq
    · exact start_absurd (start_kind hp hX hg he hub hs) hk (by kinds)
    · exact (rows_of hp hr g).no_inval hg hq he hk
  elected := by
    intro g k e ml b hg he hm hb hel hnw
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    rcases dispatch hp hX ht he hub with hs | hq
    · rcases start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -, hwon⟩ | h | h <;> rw [h] at hm <;>
        simp only [namedMbar, reduceCtorEq] at hm
      exact hwon
    · exact (rows_of hp hr g).elected hg hq he hm hb hel hnw
  exit_bar0 := by
    intro g k pc hg he
    have hub : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
    rcases dispatch hp hX ht he hub with hs | ⟨-, d, hσ⟩
    · exact (start_absurd (start_kind hp hX hg he hub hs) rfl (by kinds)).elim
    · obtain ⟨j, hj, pc', hb⟩ := bar0_before hp hX he hσ
      exact ⟨j, hj, pc', none, hb⟩
  no_clc := by
    intro g k e sp tg hg he hk
    have hub := ub_of hk fun _ h => by cases h
    rcases dispatch hp hX ht he hub with hs | hq
    · exact start_absurd (start_kind hp hX hg he hub hs) hk (by kinds)
    · exact (rows_of hp hr g).no_clc hg hq he hk
  commit_self := by
    intro g k e sp hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).commit_self hg hq he hk
  commit_rank := by
    intro g k e sp r l hg he hk ht'
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).commit_rank hg hq he hk ht'
  copy_group := by
    intro g k e sc hg he hk
    rcases dispatch hp hX ht he (ub_of hk fun _ h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (ub_of hk fun _ h => by cases h) hs) hk
        (by kinds)).elim
    · exact (rows_of hp hr g).copy_group hg hq he hk

end Ring

/-! ## The schedules -/

/-- The warp-uniform barrier sequence (`SchedFacts.bar_uniform`). -/
@[expose] def BarUniform (L : Launch) (X : Execution) : Prop :=
  ∀ {g h i j e f}, g < L.threads → h < L.threads → cta L g = cta L h →
    Iface.warp L g = Iface.warp L h → At X g i e → At X h j f → isBarEv e = true →
    isBarEv f = true → (pre X g i).countP isBarEv = (pre X h j).countP isBarEv → e.kind = f.kind

/-- **Role `r`'s CTA-barrier schedule**: given the scheduled collective values, its `n`-th
CTA-barrier event (the startup's included) is `B (cta) (warp) n`. -/
@[expose] def BarRow (p : Params) (L : Launch) (X : Execution) (S : TraceSched.CollSched L)
    (B : Nat → Nat → Nat → Kind) (r : Role) : Prop :=
  ∀ g k e, g < L.threads → InRole p L X g k r → (∀ k', TraceSched.RecvBefore L X S g k') →
    X.get (g, k) = some e → isBarEv e = true →
    e.kind = B (cta L g) (Thread.warp L g) ((pre X g k).countP isBarEv)

/-- **The warp-uniform barrier sequence from the roles' barrier schedules.** -/
theorem barUniform (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L} {B : Nat → Nat → Nat → Kind}
    (hB0 : ∀ c w, B c w 0 = .bar barStart none .sync)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hrow : ∀ g < L.threads, BarRow p L X S B (Role.ofWarp (Thread.warp L g))) :
    BarUniform L X := by
  have key : ∀ {g k e}, g < L.threads → At X g k e → isBarEv e = true →
      e.kind = B (cta L g) (Thread.warp L g) ((pre X g k).countP isBarEv) := by
    intro g k e hg he hb
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
      obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isBarEv] at hb
    rcases dispatch hp hX ht he hub with hs | hq
    · obtain ⟨hk, hc⟩ := start_bar_first hp hX he hb hs
      rw [hk, hc, hB0]
    · exact hrow g hg g k e hg hq (hrb g hg) he hb
  intro g h i j e f hg hh hc hw he hf hbe hbf hn
  have hw' : Thread.warp L g = Thread.warp L h := hw
  rw [key hg he hbe, key hh hf hbf, hc, hn, hw']

/-! ## The static selection of the poll branches (`pollAgree`) -/

/-- The instruction pair of a poll branch: a guarded uniform branch on the predicate of the poll
before it. -/
private def pollPair : Option Instr → Option Instr → Bool
  | some ⟨some (p, _), .bra _ true⟩, some ⟨none, .mbarWait dst ..⟩ => p == dst
  | _, _ => false

/-- One pass over the code: every poll pair is at a listed site. -/
private def pollPass (sites : List Nat) : Option Instr → Nat → List Instr → Bool
  | _, _, [] => true
  | prev, i, ins :: rest =>
    (!pollPair (some ins) prev || sites.contains i) && pollPass sites (some ins) (i + 1) rest

private theorem pollPass_ok : pollPass Assumptions.pollAgreeSites none 0 kernel.code = true := by
  decide +kernel

private theorem pollPass_spec {sites : List Nat} : ∀ (l : List Instr) (prev : Option Instr)
    (i : Nat), pollPass sites prev i l = true → ∀ j,
      pollPair l[j]? (if j = 0 then prev else l[j - 1]?) = true → sites.contains (i + j) = true
  | [], prev, i, _, j, h => by simp [pollPair] at h
  | ins :: rest, prev, i, hp, j, h => by
    simp only [pollPass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, ↓reduceIte] at h
      rcases hp.1 with h' | h'
      · rw [h] at h'; cases h'
      · simpa using h'
    | succ j =>
      have := pollPass_spec rest (some ins) (i + 1) hp.2 j (by
        cases j with
        | zero => simpa using h
        | succ j => simpa using h)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-- **Every poll branch is selected by `pollAgree`.** -/
theorem pollBranch_sel : ∀ pc, V5.pollBranch kernel (pc + 1) = true →
    Assumptions.all.any (·.uniPoll (pc + 1)) = true := by
  intro pc h
  rw [Assumptions.all_uniPoll]
  have hp : pollPair kernel.code[pc + 1]? kernel.code[pc]? = true := by
    simp only [V5.pollBranch, Bool.and_eq_true] at h
    obtain ⟨-, hm⟩ := h
    simp only [Nat.add_sub_cancel] at hm
    unfold pollPair
    split at hm <;> simp_all
  have := pollPass_spec _ _ _ pollPass_ok (pc + 1) (by simpa using hp)
  simpa using this

/-! ## The order of a poll's rounds -/

/-- **Role `r`'s polls of one position on different objects are ordered by round.** -/
@[expose] def PollOrd (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ {g h k k' pc ml ml' par par' ok ok' acq acq' sc sc'}, g < L.threads → h < L.threads →
    g ≠ h → SameWarp L g h → InRole p L X g k r → InRole p L X h k' r →
    X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait ml' par' ok' acq' sc'⟩ → ml ≠ ml' →
    pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
    V5.PollBefore L kernel X (g, k) (h, k')

/-- **The rounds of every poll are ordered**, from the roles' `PollOrd`. -/
theorem pollRounds (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X)
    (hord : ∀ g < L.threads, PollOrd p L X (Role.ofWarp (Thread.warp L g))) :
    V5.PollRounds L kernel Assumptions.all X := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh hgh hw he he' hpb hd hlt
  have hne : ml ≠ ml' := by
    rcases hd with hd | hd
    · exact hd
    · rw [pollBranch_sel pc hpb] at hd; cases hd
  have hw' : Thread.warp L h = Thread.warp L g := hw.2.symm
  rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
  · exact (start_absurd (start_kind hp hX hg he (fun f h => by cases h) hs) rfl
      (by kinds)).elim
  rcases dispatch hp hX ht he' (fun f h => by cases h) with hs' | hq'
  · exact (start_absurd (start_kind hp hX hh he' (fun f h => by cases h) hs') rfl
      (by kinds)).elim
  rw [hw'] at hq'
  exact hord g hg hg hh hgh hw hq hq' he he' hne hlt

/-- **Role `r`'s poll schedule**: given the scheduled collective values, its poll at `pc` in
round `n` (`n` successful polls at `pc` before it) is of object and parity `R (cta) (warp) pc n`. -/
@[expose] def PollRow (p : Params) (L : Launch) (X : Execution) (S : TraceSched.CollSched L)
    (R : Nat × Nat → Nat → Nat → Loc × Nat) (r : Role) : Prop :=
  ∀ g k pc ml par ok acq sc, g < L.threads → InRole p L X g k r →
    (∀ k', TraceSched.RecvBefore L X S g k') →
    X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩ →
    R (cta L g, Thread.warp L g) pc (pollRound pc ((X.tr g).take k)) = (ml, par % 2)

/-- **Synchronized polls from the roles' poll schedules**, the static selection of every poll
branch by `pollAgree`, and the ordering of rounds (`V5.PollRounds`). -/
theorem pollSynced (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hrow : ∀ g < L.threads, PollRow p L X S R (Role.ofWarp (Thread.warp L g)))
    (hsel : ∀ pc, V5.pollBranch kernel (pc + 1) = true →
      Assumptions.all.any (·.uniPoll (pc + 1)) = true)
    (hord : V5.PollRounds L kernel Assumptions.all X) :
    V5.PollSynced L kernel Assumptions.all X := by
  refine V5.pollSynced_of_rounds (fun g => (cta L g, Thread.warp L g)) R
    (fun {g h} hw => ?_) (fun {g k pc ml par ok acq sc} hg he => ?_) hsel hord
  · have hc : cta L g = cta L h := hw.1.2.2
    have hw' : Thread.warp L g = Thread.warp L h := hw.2
    rw [hc, hw']
  · have hub : ∀ f, (Event.mk pc (.wait ml par ok acq sc)).kind ≠ .ub f := fun f h => by cases h
    rcases dispatch hp hX ht he hub with hs | hq
    · exact (start_absurd (start_kind hp hX hg he hub hs) rfl (by kinds)).elim
    · exact hrow g hg g k pc ml par ok acq sc hg hq (hrb g hg) he

section Sched

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : Frame.Tracked (ctl p L) X) (hr : RoleFacts p L X)
include hp hX ht hr

omit ht hr in
/-- A CTA-barrier event at a startup state is the startup's `bar.sync 0`. -/
private theorem start_bar {g k : Nat} (hg : g < L.threads) {pc id : Nat} {cnt : Option Nat}
    {md : BarMode} (he : At X g k ⟨pc, .bar id cnt md⟩) (hs : InStart p L X g k) :
    id = barStart ∧ cnt = none ∧ md = .sync := by
  have hub : ∀ f, (Event.mk pc (.bar id cnt md)).kind ≠ .ub f := fun f h => by cases h
  rcases start_kind hp hX hg he hub hs with
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;>
    simp only [reduceCtorEq, Kind.bar.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Every barrier-0 event belongs to the startup. -/
theorem start_of_bar0 {g k pc : Nat} {cnt : Option Nat} {md : BarMode}
    (hg : g < L.threads) (he : At X g k ⟨pc, .bar barStart cnt md⟩) : InStart p L X g k := by
  rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
  · exact hs
  · exact ((rows_of hp hr g).no_bar0 hg hq he rfl).elim

/-- **The schedules**, given the warp-uniform barrier sequence and the synchronized polls. -/
theorem schedFacts (hu : BarUniform L X) (hps : V5.PollSynced L kernel Assumptions.all X) :
    SchedFacts L X where
  bar0 := by
    intro g k pc cnt md hg he
    exact (start_bar hp hX hg he (start_of_bar0 hp hX ht hr hg he)).2.2
  bar_count := by
    intro g k e id cnt md hg he hk
    rcases dispatch hp hX ht he (fun f h => by rw [hk] at h; cases h) with hs | hq
    · obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      obtain ⟨rfl, rfl, -⟩ := start_bar hp hX hg he hs
      simp [barCount]
    · exact (rows_of hp hr g).bar_count hg hq he hk
  bar_uniform := hu
  reg_once := by
    intro g i j e f inc inc' n n' t t' hg hi hj he hf
    rcases dispatch hp hX ht hi (fun _ h => by rw [he] at h; cases h) with hsi | hqi
    · exact (start_absurd (start_kind hp hX hg hi (fun _ h => by rw [he] at h; cases h) hsi) he
        (by kinds)).elim
    rcases dispatch hp hX ht hj (fun _ h => by rw [hf] at h; cases h) with hsj | hqj
    · exact (start_absurd (start_kind hp hX hg hj (fun _ h => by rw [hf] at h; cases h) hsj) hf
        (by kinds)).elim
    have ri := ((rows_of hp hr g).reg hg hqi hi he).1
    have rj := ((rows_of hp hr g).reg hg hqj hj hf).1
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (rj i h hqi).elim
    · exact h
    · exact (ri j h hqj).elim
  reg_uniform := by
    intro g h i j e f inc inc' n n' t t' hg hh _ hw hi hj he hf
    rcases dispatch hp hX ht hi (fun _ h => by rw [he] at h; cases h) with hsi | hqi
    · exact (start_absurd (start_kind hp hX hg hi (fun _ h => by rw [he] at h; cases h) hsi) he
        (by kinds)).elim
    rcases dispatch hp hX ht hj (fun _ h => by rw [hf] at h; cases h) with hsj | hqj
    · exact (start_absurd (start_kind hp hX hh hj (fun _ h => by rw [hf] at h; cases h) hsj) hf
        (by kinds)).elim
    obtain ⟨-, a1, a2⟩ := (rows_of hp hr g).reg hg hqi hi he
    obtain ⟨-, b1, b2⟩ := (rows_of hp hr h).reg hh hqj hj hf
    have hw' : Thread.warp L g / 4 = Thread.warp L h / 4 := hw
    rw [a1, b1, a2, b2, hw']
    exact ⟨rfl, rfl⟩
  poll_synced := hps
  elect_full := by
    intro g k pc mask inst ld hg he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · rcases start_kind hp hX hg he (fun f h => by cases h) hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;>
        simp only [reduceCtorEq, Kind.elect.injEq] at h
      exact h.1
    · exact (rows_of hp hr g).elect_full hg hq he
  bar_group := by
    intro g k pc id cnt md hg he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · obtain ⟨rfl, -, -⟩ := start_bar hp hX hg he hs
      have := warp_lt hp g
      simp only [barGroup, ↓reduceIte, Finset.mem_range]
      exact this
    · exact (rows_of hp hr g).bar_group hg hq he
  arrive_ids := by
    intro g k pc id cnt hg he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · exact absurd (start_bar hp hX hg he hs).2.2 (by decide)
    · exact (rows_of hp hr g).arrive_ids hg hq he
  bar2_last := by
    intro g i j pc cnt f hg hi hij hj
    rcases dispatch hp hX ht hi (fun f h => by cases h) with hs | hq
    · exact absurd (start_bar hp hX hg hi hs).1 (by decide)
    · exact (rows_of hp hr g).bar2_last hg hq hi hij hj
  stat_mode := by
    intro g k pc cnt md st q hg hst hq4 he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · have := (start_bar hp hX hg he hs).1
      simp only [statId, barStart] at this; omega
    · exact (rows_of hp hr g).stat_mode hg hq hst hq4 he
  bar_warp := by
    intro g k pc cnt md hg he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · exact absurd (start_bar hp hX hg he hs).1 (by decide)
    · exact (rows_of hp hr g).bar_warp hg hq he
  bar_sync := by
    intro g k pc cnt md hg he hc
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · exact absurd (start_bar hp hX hg he hs).1 (by decide)
    · exact (rows_of hp hr g).bar_sync hg hq he hc
  bar_exit := by
    intro g k pc hg hw he
    rcases dispatch hp hX ht he (fun f h => by cases h) with hs | hq
    · exact (start_absurd (start_kind hp hX hg he (fun f h => by cases h) hs) rfl
        (by kinds)).elim
    · exact (rows_of hp hr g).bar_exit hg hq hw he
  ldst := by
    intro g k e hg he hl
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
      obtain ⟨pc, kd⟩ := e
      simp only at h
      subst h
      simp [isLdSt] at hl
    rcases dispatch hp hX ht he hub with hs | hq
    · exfalso
      obtain ⟨pc, kd⟩ := e
      rcases start_kind hp hX hg he hub hs with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;> simp only at h <;> subst h <;>
        simp [isLdSt] at hl
    · exact (rows_of hp hr g).ldst hg hq he hl
  ldst_shape := by
    intro g k pc a vals sh hg he
    have hub : ∀ {kd : Kind} (_ : At X g k ⟨pc, kd⟩) (_ : kd = .tc (.ld a vals sh) ∨
        kd = .tc (.st a vals sh)), ∀ f, kd ≠ .ub f := by
      rintro kd - (rfl | rfl) f h <;> cases h
    rcases he with he | he
    · rcases dispatch hp hX ht he (hub he (.inl rfl)) with hs | hq
      · exact (start_absurd (start_kind hp hX hg he (hub he (.inl rfl)) hs) rfl
          (by kinds)).elim
      · exact (rows_of hp hr g).ldst_shape hg hq (.inl he)
    · rcases dispatch hp hX ht he (hub he (.inr rfl)) with hs | hq
      · exact (start_absurd (start_kind hp hX hg he (hub he (.inr rfl)) hs) rfl
          (by kinds)).elim
      · exact (rows_of hp hr g).ldst_shape hg hq (.inr he)

end Sched

/-! ## The bundle -/

section Bundle

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : Frame.Tracked (ctl p L) X) (hr : RoleFacts p L X)
include hp hX ht hr

/-- No thread copies into Tensor Memory (`tcgen05.cp`). -/
theorem no_cp : ∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c) := by
  intro g k e c hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  rcases dispatch hp hX ht he hub with hs | hq
  · exact start_absurd (start_kind hp hX hg he hub hs) hk (by kinds)
  · exact (rows_of hp hr g).no_cp c hg hq he hk

/-- No thread shifts Tensor Memory (`tcgen05.shift`). -/
theorem no_shift : ∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e →
    e.kind ≠ .tc (.shift s) := by
  intro g k e c hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  rcases dispatch hp hX ht he hub with hs | hq
  · exact start_absurd (start_kind hp hX hg he hub hs) hk (by kinds)
  · exact (rows_of hp hr g).no_shift c hg hq he hk

/-- Only the MMA warp allocates, relinquishes and deallocates Tensor Memory. -/
theorem tmem_ops : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
    e.kind = .tc (.resource grp dst r) → IsMma L g := by
  intro g k e grp dst r hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  rcases dispatch hp hX ht he hub with hs | hq
  · exact (start_absurd (start_kind hp hX hg he hub hs) hk (by kinds)).elim
  · exact (rows_of hp hr g).tmem_ops hg hq he hk

/-- Only the MMA warp issues `tcgen05.mma` (`MmaFacts.mma_role`). -/
theorem mma_role : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g := by
  intro g k e hg he hm
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isMmaEv] at hm
  rcases dispatch hp hX ht he hub with hs | hq
  · exfalso
    obtain ⟨pc, kd⟩ := e
    rcases start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨n, h, -⟩ | h | h <;> simp only at h <;> subst h <;>
      simp [isMmaEv] at hm
  · exact (rows_of hp hr g).no_mma hg hq he hm

/-- **The thread facts**, from the role rows and the role bundles (each given the mbarrier facts),
the warp-uniform barrier sequence and the synchronized polls. -/
theorem threadFacts_of (hu : BarUniform L X) (hps : V5.PollSynced L kernel Assumptions.all X)
    (hld : RingFacts L X → LdFacts L X)
    (hmma : RingFacts L X →
      (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
      (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
      (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
        e.kind = .tc (.resource grp dst r) → IsMma L g) →
      (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X)
    (hsoft : RingFacts L X → SoftFacts L X) (hcorr : RingFacts L X → CorrFacts L X)
    (hepi : RingFacts L X → EpiFacts L X) : ThreadFacts L X :=
  have hring := ringFacts hp hX ht hr
  { ring := hring
    ld := hld hring
    mma := hmma hring (no_cp hp hX ht hr) (no_shift hp hX ht hr) (tmem_ops hp hX ht hr)
      (mma_role hp hX ht hr)
    soft := hsoft hring
    corr := hcorr hring
    epi := hepi hring
    sched := schedFacts hp hX ht hr hu hps }

end Bundle

/-! ## Everything from the roles' lane-local facts -/

/-- **The thread facts from the roles' lane-local facts**: a closed-form collective schedule `S`
with its roles' ledgers, barrier schedule `B` and poll schedule `R`; the roles' pointwise
`KeepsAtR`; and, under tracking, the roles' rows and bundles. -/
theorem threadFacts_of_roles (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (S : TraceSched.CollSched L) (B : Nat → Nat → Nat → Kind)
    (R : Nat × Nat → Nat → Nat → Loc × Nat)
    (h0 : ∀ g j, j < 3 → S.shfl g j = true ∧ S.op g j = vOf L g j) (hT : ∀ g, 3 ≤ S.total g)
    (hled : ∀ g < L.threads, TraceSched.RoleLedger p L X S g (Role.ofWarp (Thread.warp L g)))
    (hK : ∀ g < L.threads, TraceSched.KeepsAtR p L X S g (Role.ofWarp (Thread.warp L g)))
    (hB0 : ∀ c w, B c w 0 = .bar barStart none .sync)
    (hbar : ∀ g < L.threads, BarRow p L X S B (Role.ofWarp (Thread.warp L g)))
    (hpoll : ∀ g < L.threads, PollRow p L X S R (Role.ofWarp (Thread.warp L g)))
    (hpo : ∀ g < L.threads, PollOrd p L X (Role.ofWarp (Thread.warp L g)))
    (hr : Frame.Tracked (ctl p L) X → RoleFacts p L X)
    (hld : Frame.Tracked (ctl p L) X → RingFacts L X → LdFacts L X)
    (hmma : Frame.Tracked (ctl p L) X → RingFacts L X →
      (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
      (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
      (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
        e.kind = .tc (.resource grp dst r) → IsMma L g) →
      (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X)
    (hsoft : Frame.Tracked (ctl p L) X → RingFacts L X → SoftFacts L X)
    (hcorr : Frame.Tracked (ctl p L) X → RingFacts L X → CorrFacts L X)
    (hepi : Frame.Tracked (ctl p L) X → RingFacts L X → EpiFacts L X) : ThreadFacts L X :=
  have hs := TraceSched.sched hp hX hK (TraceSched.ledger_of hp hX h0 hT hled)
  have ht := hs.1
  threadFacts_of hp hX ht (hr ht) (barUniform hp hX ht hB0 hs.2.1 hbar)
    (pollSynced hp hX ht hs.2.1 hpoll pollBranch_sel (pollRounds hp hX ht hpo)) (hld ht)
    (hmma ht) (hsoft ht) (hcorr ht)
    (hepi ht)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Facts
