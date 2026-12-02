-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.NextColl
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScan
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.Facts
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0

public section

/-! # The lag of a warp's lanes from warp schedules (`Ref/NextLag.lean`)

`NextColl.WarpLag` asks, at a warp collective of a released lane `g`, that every lane of its
warp joins the collective or is behind (pending and earlier in `Time.timed`). Here it is reduced
to a **warp schedule** of each group of lanes (`WarpSched`): a site predicate `isC` (the state's
site fires a warp collective) and a function `S key n` of the warp key `(cta, warp)` and the
number `n` of warp collectives made so far such that

* a collective site's time is `S key n`, any other state's time is more than one below it, and
  `S` grows by more than one per collective;
* two lanes of a warp at collective sites with as many collectives are at one pc with one static
  part, and released together;
* an exited lane made more collectives than any lane at a collective site.

With the recorded static parts (`V5.Progress.WarpRec`, whence no lane is ahead,
`V5.Progress.no_ahead`) this gives `WarpLag.coll` (`coll_of`). The counts are free on the counted
time machine (`Time.stateAt_tm`). The blocked forms (`reg`, `tc`, `arrive`) are a collective
schedule (`V5.Progress.CollSched`) of the class of the blocking event, as for the CTA barriers
(`lag_blocked`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.NextLag
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl

noncomputable section

/-- The warp key of a thread: its CTA and its warp. -/
@[expose] def wkey (L : Launch) (g : Nat) : Nat × Nat := (g / L.block, warp L g)

/-- The warp collectives of thread `g` before its event `k`. -/
abbrev ncoll (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP isWarpColl

theorem wkey_eq {L : Launch} {g h : Nat} (hw : SameWarp L g h) : wkey L g = wkey L h := by
  simp only [wkey, warp]; rw [hw.1.2.2, hw.2]

/-- **A warp schedule** of the lanes `Grp` (closed under `SameWarp`). -/
structure WarpSched (p : Params) (L : Launch) (X : Execution) (Grp : Nat → Prop)
    (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat) : Prop where
  /-- The schedule grows with every collective. -/
  mono : ∀ c n, S c n < S c (n + 1)
  /-- An event of a state is a warp collective exactly at a collective site. -/
  ev : ∀ {g k : Nat} {σ : (ctl p L g).D} {e : Event}, g < L.threads → Grp g →
    Frame.stateAt (ctl p L) X g k = some (some σ) → X.get (g, k) = some e →
    isWarpColl e = isC g σ
  /-- A collective site is at `S`, any other state before it. -/
  time : ∀ {g k : Nat} {σ : (ctl p L g).D}, g < L.threads → Grp g → k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some σ) →
    (isC g σ = true → Time.time p L g (σ, cnt X g k) = S (wkey L g) (ncoll X g k)) ∧
    (isC g σ = false → Time.time p L g (σ, cnt X g k) < S (wkey L g) (ncoll X g k))
  /-- A pending lane's machine has not stopped at its trace's end. -/
  stop : ∀ {g : Nat}, g < L.threads → Grp g → Frame.Pending L X g →
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none
  /-- An end state whose site template is a warp collective is a collective site. -/
  tmpl : ∀ {g : Nat} {σ : (ctl p L g).D} {t : TState} {ins : Instr}, g < L.threads → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) → (ctl p L g).AtD σ t →
    (ctl p L g).inv σ → kernel.code[(ctl p L g).pc σ]? = some ins →
    (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true → isC g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full
  /-- Two lanes at collective end sites with as many collectives are at one pc with one static
  part, and released together. -/
  same : ∀ {g h : Nat} {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr},
    SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
    Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ) →
    isC g σ = true → isC h τ = true →
    ncoll X g (X.tr g).length = ncoll X h (X.tr h).length →
    (ctl p L g).AtD σ t → (ctl p L h).AtD τ t' → kernel.code[(ctl p L g).pc σ]? = some ins →
    (ctl p L g).inv σ → (ctl p L h).inv τ →
    (∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f) →
    (∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
      ∀ f, eventTmpl Assumptions.all L h t' ins'.op ≠ .ub f) →
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op)
  /-- Two lanes at collective end sites with as many collectives are released together. -/
  rel : ∀ {g h : Nat} {σ : (ctl p L g).D} {τ : (ctl p L h).D}, SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
    Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ) →
    isC g σ = true → isC h τ = true →
    ncoll X g (X.tr g).length = ncoll X h (X.tr h).length →
    Step.Released L X g → Step.Released L X h
  /-- An exited lane made more collectives than a lane of its warp at a collective site. -/
  exit : ∀ {g h j pc : Nat} {σ : (ctl p L g).D}, SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) → isC g σ = true →
    X.get (h, j) = some ⟨pc, .exit⟩ → ncoll X g (X.tr g).length < ncoll X h (X.tr h).length

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## End states -/

/-- **A pending lane that reaches an event template other than undefined behaviour is followed
at its trace's end**, at a concrete state of its end state whose template that is. -/
theorem end_state (hp : Pre p L m)
    (ht : Frame.Tracked (ctl p L) X) {g : Nat} (hg : g < L.threads) {t t1 : TState}
    {tm : Tmpl} (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1)
    (hout : out kernel Assumptions.all L g t1 = .ev tm) (hnu : ∀ f, tm ≠ .ub f) :
    ∃ σ, Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) ∧
      (ctl p L g).AtD σ t1 ∧ (ctl p L g).inv σ ∧ ∃ ins,
        kernel.code[(ctl p L g).pc σ]? = some ins ∧
        eventTmpl Assumptions.all L g t1 ins.op = tm := by
  have hC : ∀ g < L.threads, (ctl p L g).Sound := fun _ hg => ctl_sound hp hg
  have dead : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t →
      False := fun hd => by
    obtain ⟨f, hf⟩ := hd.all hl ⟨_, hout⟩
    rw [hout] at hf
    cases hf
    exact hnu f rfl
  rcases hσ : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ
  · exact (dead (Frame.end_dead hC hg hrun hσ)).elim
  · exact (ht g _ hg hσ).elim
  · rcases Frame.end_at_or_dead hC hg hrun hσ with
      ⟨t2, ins, hl2, hat, hinv, hc, hout2⟩ | hd
    · have := V5.Core.stop_unique hl hl2 ⟨_, hout⟩ ⟨_, hout2⟩
      subst this
      rw [hout] at hout2
      cases hout2
      exact ⟨σ, rfl, hat, hinv, ins, hc, rfl⟩
    · exact (dead hd).elim

/-! ## Times from a warp schedule -/

/-- **A lane of a scheduled group is no later than the schedule at its collectives**, and earlier
unless its followed end state is a collective site. -/
theorem threadTime_sched {Grp : Nat → Prop} {isC : ∀ g, (ctl p L g).D → Bool}
    {S : Nat × Nat → Nat → Nat} (hW : WarpSched p L X Grp isC S) (hpos : ∀ c n, 0 < S c n)
    {h : Nat} (hh : h < L.threads) (hG : Grp h) (hpd : Frame.Pending L X h) :
    threadTime (timed p L) X h ≤ S (wkey L h) (ncoll X h (X.tr h).length) ∧
      ((∃ τ, Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ) ∧ isC h τ = true) ∨
        threadTime (timed p L) X h < S (wkey L h) (ncoll X h (X.tr h).length)) := by
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
    ⟨τ, hτ, htt⟩ | ⟨τ, -, hnone, -⟩ | htt
  · rw [htt]
    have := hW.time hh hG le_rfl hτ
    cases hc : isC h τ
    · have := this.2 hc; exact ⟨by omega, .inr (by omega)⟩
    · exact ⟨(this.1 hc).le, .inl ⟨τ, hτ, hc⟩⟩
  · exact (hW.stop hh hG hpd hnone).elim
  · rw [htt]; exact ⟨Nat.zero_le _, .inr (hpos _ _)⟩

/-! ## The lag at a released warp collective -/

/-- The code has no mode vote. -/
theorem noVoteMode : kernel.code.all (fun ins => !voteModeOp ins.op) = true := by
  decide +kernel

theorem sched_lt' {S : Nat × Nat → Nat → Nat} (hm : ∀ c n, S c n < S c (n + 1))
    (c : Nat × Nat) {a b : Nat} (h : a < b) : S c a < S c b :=
  sched_lt hm c h

/-- **`WarpLag.coll` from a warp schedule** of a group closed under `SameWarp`, with the recorded
static parts of the warps (no lane is ahead). -/
theorem coll_of (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hrec : WarpRec (ctl p L) X (wkey L)) {Grp : Nat → Prop}
    (hGw : ∀ {g h}, SameWarp L g h → Grp g → Grp h) {isC : ∀ g, (ctl p L g).D → Bool}
    {S : Nat × Nat → Nat → Nat} (hW : WarpSched p L X Grp isC S) (hpos : ∀ c n, 0 < S c n)
    {g pc : Nat} {s : CollShape} (hG : Grp g) (hJ : JoinsAt L X g pc s) :
    s.Full ∧ ∀ h, SameWarp L g h → JoinsAt L X h pc s ∨ Behind p L X g h := by
  have hX := hmax.1
  have hC : ∀ g < L.threads, (ctl p L g).Sound := fun _ hg => ctl_sound hp hg
  obtain ⟨hpd, hrel, t, t1, tm, hrun, hl, hout, hpc, hsh⟩ := hJ
  have hg := hpd.1
  have hnu : ∀ f, tm ≠ .ub f := fun f h => by subst h; cases hsh
  obtain ⟨σ, hσ, hat, hinv, ins, hc, htm⟩ := end_state hp ht hg hrun hl hout hnu
  have hsh' : tmplShape (eventTmpl Assumptions.all L g t1 ins.op) = some s := by rw [htm]; exact hsh
  obtain ⟨hcσ, hfull⟩ := hW.tmpl hg hG hσ hat hinv hc (by rw [hsh']; rfl)
  have htg : threadTime (timed p L) X g = S (wkey L g) (ncoll X g (X.tr g).length) := by
    rw [threadTime_of hσ]; exact (hW.time hg hG le_rfl hσ).1 hcσ
  refine ⟨hfull s hsh', fun h hs => ?_⟩
  have hh : h < L.threads := hs.1.2.1
  have hGh := hGw hs hG
  have hkey := wkey_eq hs
  -- no lane is ahead
  have hle : ncoll X h (X.tr h).length ≤ ncoll X g (X.tr g).length := by
    simp only [ncoll, List.take_length]
    by_contra hlt
    exact no_ahead noVoteMode (fun hw => wkey_eq hw) hX hC ht hub hrec hg hs hrun (by omega)
  -- the lane has not exited
  have hpdh : Frame.Pending L X h := ⟨hh, noCanceled hX, fun pc' hx =>
    absurd (hW.exit hs hG hσ hcσ (exit_get hx)) (by omega)⟩
  obtain ⟨hle', hor⟩ := threadTime_sched hW hpos hh hGh hpdh
  rw [← hkey] at hle' hor
  rcases Nat.lt_or_ge (ncoll X h (X.tr h).length) (ncoll X g (X.tr g).length) with hlt | hge
  · exact .inr ⟨hpdh, by rw [htg]; exact lt_of_le_of_lt hle' (sched_lt' hW.mono _ hlt)⟩
  have heq : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length := by omega
  rcases hor with ⟨τ, hτ, hcτ⟩ | hlt
  · have hrelh := hW.rel hs hG hσ hτ hcσ hcτ heq hrel
    obtain ⟨th, hrunh⟩ := Frame.run_some hX hub hpdh
    have hnd : ∀ t2 f, Relation.ReflTransGen (Tau kernel Assumptions.all L h) th t2 →
        out kernel Assumptions.all L h t2 = .ev (.ub f) → False := by
      intro t2 f hl2 hf
      have hne : X.tr h ≠ [] ∨ Step.Launched L X h := .inr (launched hX h)
      obtain ⟨Y, hY, hle2, hsz⟩ := Step.plain_counted_extension hX hh hne hrelh hrunh hl2
        (o := none) ⟨_, hf, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
        (hX.tmemPairResult.snoc_not_wr nofun) (V5.Descent.wf_snoc_q wfQuiet hX rfl rfl)
      have := hmax.2 Y hY hle2
      omega
    rcases Frame.end_at_or_dead hC hh hrunh hτ with
      ⟨t1', insh, hl', hat', hinv', hc', hout'⟩ | hd
    · left
      have hnuh : ∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
          ∀ f, eventTmpl Assumptions.all L h t1' ins'.op ≠ .ub f := by
        intro ins' hc2 f hf
        rw [hc'] at hc2
        obtain rfl := Option.some.inj hc2
        exact hnd t1' f hl' (by rw [hout', hf])
      have hnug : ∀ f, eventTmpl Assumptions.all L g t1 ins.op ≠ .ub f := by
        rw [htm]; exact hnu
      obtain ⟨hpc', hsh2⟩ := hW.same hs hG hσ hτ hcσ hcτ heq hat hat' hc hinv hinv' hnug hnuh
      have hins : insh = ins := by
        rw [← hpc'] at hc'; rw [hc] at hc'; exact (Option.some.inj hc').symm
      subst hins
      refine ⟨hpdh, hrelh, th, t1', _, hrunh, hl', hout', ?_, ?_⟩
      · rw [(ctl p L h).atD_pc hat', ← hpc', ← (ctl p L g).atD_pc hat, hpc]
      · rw [hsh2, hsh']
    · exfalso
      obtain ⟨t2, f, hl2, hf⟩ := hd
      exact hnd t2 f hl2 hf
  · exact .inr ⟨hpdh, by rw [htg, heq]; exact hlt⟩

/-! ## The lag at a blocked last event -/

/-- **A lane short of a blocked lane's event of a scheduled class is behind it.** The class
`cls` is a collective schedule of the warp's lanes (`CollSched`, key the warp), the blocked
lane's last event is of the class and moved it later (`hafter`), and a lane of the warp that has
exited made more events of the class (`hexit`). -/
theorem lag_blocked {cls : Event → Bool} {Grp : Nat → Prop}
    (hGw : ∀ {g h}, SameWarp L g h → Grp g → Grp h) {S : Nat × Nat → Nat → Nat}
    (hs : CollSched (timed p L) X cls (wkey L) Grp S) {g h : Nat} (hG : Grp g)
    (hw : SameWarp L g h) (_hlen : 0 < (X.tr g).length)
    (hlast : ∃ e, X.get (g, (X.tr g).length - 1) = some e ∧ cls e = true)
    (hafter : ∀ {d : ((timed p L).code g).D},
      Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d) →
      (timed p L).time g d < threadTime (timed p L) X g)
    (hd : ∃ d, Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d))
    (hexit : ∀ {j pc}, X.get (h, j) = some ⟨pc, .exit⟩ →
      ((X.tr g).take ((X.tr g).length - 1)).countP cls < (X.tr h).countP cls)
    (hc : (X.tr h).countP cls ≤ ((X.tr g).take ((X.tr g).length - 1)).countP cls)
    (hX : Consistent L kernel Assumptions.all m X) : Behind p L X g h := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨e, he, hce⟩ := hlast
  obtain ⟨d, hdd⟩ := hd
  refine ⟨⟨hh, noCanceled hX, fun pc hx => absurd (hexit (exit_get hx)) (by omega)⟩, ?_⟩
  exact lt_of_le_of_lt (lag_of_sched hs hg hh hG (hGw hw hG) (wkey_eq hw).symm hdd he hce hc)
    (hafter hdd)

/-- A thread with more events of a class than `k` has its `k`-th. -/
theorem kth_of_lt {cls : Event → Bool} {h k : Nat} (hk : k < (X.tr h).countP cls) :
    ∃ j e, X.get (h, j) = some e ∧ cls e = true ∧ ((X.tr h).take j).countP cls = k := by
  obtain ⟨j, e, hj, hq, hjo⟩ := NamedBar.exists_ordinal cls (X.tr h) hk
  exact ⟨j, e, hj, hq, hjo⟩

/-- **The lag at a blocked last event of class `cls`** for the lanes `Grp`: at a pending,
unreleased lane `g` of the group whose blocking condition `W` holds, a lane of its warp with no
more events of the class than `g` before its last event is behind `g`. -/
@[expose] def BlockedLag (p : Params) (L : Launch) (X : Execution) (Grp : Nat → Prop)
    (cls : Event → Bool) (W : Nat → Prop) : Prop :=
  ∀ {g h}, g < L.threads → Grp g → Frame.Pending L X g → ¬ Step.Released L X g → W g →
    SameWarp L g h →
    (X.tr h).countP cls ≤ ((X.tr g).take ((X.tr g).length - 1)).countP cls → Behind p L X g h

/-- **`BlockedLag` from a collective schedule** of the class (`lag_blocked`), when the blocking
condition is a last event of the class. -/
theorem blockedLag_of_sched {cls : Event → Bool} {Grp W : Nat → Prop}
    (hGw : ∀ {g h}, SameWarp L g h → Grp g → Grp h) {S : Nat × Nat → Nat → Nat}
    (hs : CollSched (timed p L) X cls (wkey L) Grp S)
    (hX : Consistent L kernel Assumptions.all m X)
    (hW : ∀ {g}, W g → ∃ e, X.get (g, (X.tr g).length - 1) = some e ∧ cls e = true)
    (hafter : ∀ {g} {d : ((timed p L).code g).D}, g < L.threads → Grp g →
      0 < (X.tr g).length →
      Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d) →
      (timed p L).time g d < threadTime (timed p L) X g)
    (hd : ∀ {g}, g < L.threads → Grp g → 0 < (X.tr g).length →
      ∃ d, Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d))
    (hexit : ∀ {g h j pc}, SameWarp L g h → Grp g → 0 < (X.tr g).length →
      X.get (h, j) = some ⟨pc, .exit⟩ →
      ((X.tr g).take ((X.tr g).length - 1)).countP cls < (X.tr h).countP cls) :
    BlockedLag p L X Grp cls W := by
  intro g h hg hG _ _ hWg hw hc
  obtain ⟨e, he, hce⟩ := hW hWg
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get he; simp only at this; omega
  exact lag_blocked hGw hs hG hw hlen ⟨e, he, hce⟩ (hafter hg hG hlen) (hd hg hG hlen)
    (hexit hw hG hlen) hc hX

/-- A pending lane has no exit event. -/
theorem pending_no_exit (hX : Consistent L kernel Assumptions.all m X) {h k pc : Nat}
    (hpd : Frame.Pending L X h) (hk : X.get (h, k) = some ⟨pc, .exit⟩) : False := by
  obtain ⟨r, hr⟩ := hX.thr h hpd.1
  have hl := run_end_last hr (j := k) hk (.inr rfl)
  apply hpd.2.2 pc
  rw [List.getLast?_eq_getElem?, show (X.tr h).length - 1 = k by omega]
  exact hk

/-- The blocking condition of a warp-collective `tcgen05` event. -/
abbrev TcW (X : Execution) (g : Nat) : Prop :=
  ∃ k, X.TcK (g, (X.tr g).length - 1) k

/-- The blocking condition of a `bar.arrive` on barrier `id`. -/
abbrev ArrW (X : Execution) (id g : Nat) : Prop :=
  ∃ pc cnt, X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .arrive⟩

/-- **`WarpLag.tc`**: a lane without a blocked lane's `tcgen05` collective is short of it. -/
theorem tc_of {Grp : Nat → Prop} (hb : BlockedLag p L X Grp isTcColl (TcW X))
    {g k h : Nat} (hg : g < L.threads) (hG : Grp g) (hpd : Frame.Pending L X g)
    (hnr : ¬ Step.Released L X g) (hK : X.TcK (g, (X.tr g).length - 1) k)
    (hw : SameWarp L g h) (hno : ∀ j, ¬ X.TcK (h, j) k) : Behind p L X g h := by
  refine hb hg hG hpd hnr ⟨k, hK⟩ hw ?_
  obtain ⟨-, hk⟩ := hK
  by_contra hlt
  push Not at hlt
  rw [hk] at hlt
  obtain ⟨j, e', hj, hq, hjo⟩ := kth_of_lt (X := X) (h := h) hlt
  exact hno j ⟨⟨e', hj, hq⟩, hjo⟩

/-- **`WarpLag.reg`**: a lane without a blocked lane's matching register request is short of it,
when two requests of a warp's lanes with one ordinal have one pc and payload (`huni`). -/
theorem reg_of (hp : Pre p L m) {Grp : Nat → Prop}
    (hb : BlockedLag p L X Grp SetMaxNReg.isRequest (RegWait L X))
    (huni : ∀ {g h i j pc pc' inc inc' n n' inst inst'}, SameWarp L g h →
      SetMaxNReg.Request X (g, i) pc inc n inst → SetMaxNReg.Request X (h, j) pc' inc' n' inst' →
      SetMaxNReg.ordinal X (g, i) = SetMaxNReg.ordinal X (h, j) →
      pc = pc' ∧ inc = inc' ∧ n = n')
    {g l : Nat} (hG : Grp g) (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g)
    (hR : RegWait L X g) (hl : l < 32)
    (hno : ∀ j, ¬ SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1) (warpLane L g l, j)) :
    Behind p L X g (warpLane L g l) := by
  have hlt : g < L.threads := hpd.1
  have hR' := hR
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR'
  have hw : SameWarp L g (warpLane L g l) := by
    have hws : l < warpSize L g := by
      unfold warpSize; rw [hp.block]
      have := Nat.mod_lt g (show 0 < 512 by omega)
      omega
    have hl' := warpLane_lt hlt hws
    exact sameWarp_symm (sameWarp_of_mem_warpLanes
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hws, rfl⟩) hl' hlt)
  refine hb hlt hG hpd hnr hR hw ?_
  by_contra hgt
  push Not at hgt
  obtain ⟨j, ⟨pc', k'⟩, hj, hq, hjo⟩ := kth_of_lt (X := X) (h := warpLane L g l) hgt
  obtain ⟨inc', n', inst', rfl⟩ : ∃ inc' n' inst', k' = .setMaxReg inc' n' inst' := by
    cases k' <;> first | exact ⟨_, _, _, rfl⟩ | simp [SetMaxNReg.isRequest] at hq
  obtain ⟨rfl, rfl, rfl⟩ := huni hw hreq hj hjo.symm
  exact hno j ⟨hw, hjo.symm, pc, inc, n, inst, inst', hreq, hj⟩

/-- **`WarpLag.arrive`**: at an unrecorded `bar.arrive`, given its barrier's group and sources,
a lane of the warp short of its arrival is behind. -/
theorem arrive_of {Grp : Nat → Prop}
    (hb : ∀ id, BlockedLag p L X Grp (Execution.isBarId id) (ArrW X id))
    (hX : Consistent L kernel Assumptions.all m X)
    {g pc id : Nat} {cnt : Option Nat} (hg : g < L.threads) (hG : Grp g)
    (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g)
    (hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .arrive⟩)
    {q : Finset Nat} (hsh : NamedBar.Shape L cnt q id) (hsrc : NamedBar.Sources L X cnt q id) :
    ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id ∧
      ∀ y, y < L.block → y / 32 = g % L.block / 32 →
        (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
          ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
        (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
          threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g := by
  refine ⟨q, hsh, hsrc, fun y hy hyw hc => ?_⟩
  have hb0 : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb0 hy
  have hw : SameWarp L g (g / L.block * L.block + y) := ⟨⟨hg, hY, hdiv.symm⟩, by rw [hmod, hyw]⟩
  have hbeh := hb id hg hG hpd hnr ⟨pc, cnt, hlast⟩ hw hc
  exact ⟨fun k pc' hk => pending_no_exit hX hbeh.1 hk, hbeh.2⟩

/-! ## The lag of a group of warps, and `WarpLag` -/

/-- **The lag facts of a group of lanes** (closed under `SameWarp`, e.g. a role's warps): a warp
schedule of its warp collectives, and the blocked lags of its register requests, its
warp-collective `tcgen05` events and its `bar.arrive`s (`BlockedLag`, e.g. from a collective
schedule, `blockedLag_of_sched`), with the group and sources of a `bar.arrive`. -/
structure GroupLag (p : Params) (L : Launch) (X : Execution) (Grp : Nat → Prop) : Prop where
  closed : ∀ {g h}, SameWarp L g h → Grp g → Grp h
  coll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
    WarpSched p L X Grp isC S ∧ ∀ c n, 0 < S c n
  reg : BlockedLag p L X Grp SetMaxNReg.isRequest (RegWait L X)
  tc : BlockedLag p L X Grp isTcColl (TcW X)
  bar : ∀ id, BlockedLag p L X Grp (Execution.isBarId id) (ArrW X id)
  /-- The group and sources of a `bar.arrive`. -/
  shape : ∀ {g pc id} {cnt : Option Nat}, g < L.threads → Grp g →
    X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .arrive⟩ →
    ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id

/-- **`WarpLag` from the lag facts of the groups** (one group per role), the recorded static
parts of the warps' collectives, uniform register requests, and the startup's first collective
(`hstart`). -/
theorem warpLag_of (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hrec : WarpRec (ctl p L) X (wkey L))
    (hstart : ∀ {g}, Frame.Pending L X g → X.tr g = [] → ∃ pc s, JoinsAt L X g pc s)
    (huni : ∀ {g h i j pc pc' inc inc' n n' inst inst'}, SameWarp L g h →
      SetMaxNReg.Request X (g, i) pc inc n inst → SetMaxNReg.Request X (h, j) pc' inc' n' inst' →
      SetMaxNReg.ordinal X (g, i) = SetMaxNReg.ordinal X (h, j) →
      pc = pc' ∧ inc = inc' ∧ n = n')
    (hgrp : ∀ g < L.threads, ∃ Grp : Nat → Prop, Grp g ∧ GroupLag p L X Grp) :
    WarpLag p L X := by
  have hX := hmax.1
  refine ⟨hstart, fun hJ => ?_, fun hpd hnr hR hl hno => ?_, fun hpd hnr hK hh hw hno => ?_,
    fun hpd hnr hlast => ?_⟩
  · obtain ⟨Grp, hG, hL⟩ := hgrp _ hJ.1.1
    obtain ⟨isC, S, hW, hpos⟩ := hL.coll
    exact coll_of hp hmax ht hub hrec hL.closed hW hpos hG hJ
  · obtain ⟨Grp, hG, hL⟩ := hgrp _ hpd.1
    exact reg_of hp hL.reg huni hG hpd hnr hR hl hno
  · obtain ⟨Grp, hG, hL⟩ := hgrp _ hpd.1
    exact tc_of hL.tc hpd.1 hG hpd hnr hK hw hno
  · obtain ⟨Grp, hG, hL⟩ := hgrp _ hpd.1
    obtain ⟨q, hsh, hsrc⟩ := hL.shape hpd.1 hG hlast
    exact arrive_of hL.bar hX hpd.1 hG hpd hnr hlast hsh hsrc

/-! ## The output warp's warp schedule -/

/-- The startup shuffles' schedule: the shuffle sites' times, with `sh 2` one later than its pc
(see the status note: `Time.startTime` must place `sh 2` at 36 for the gap the schedule needs). -/
@[expose] def startS (n : Nat) : Nat := [25, 34, 36].getD n 0

/-- **The output warp's warp schedule** (key `(cta, warp)`): the startup's three shuffles, the
first pass from `scanBase`, the rest (the second pass) from `endBase`, two per collective, as
`Time.Out.time`'s `passTime`. -/
@[expose] def epiS (p : Params) (key : Nat × Nat) (n : Nat) : Nat :=
  if n < 3 then startS n
  else if n < 3 + TraceScan.passLen p key.1 false then scanBase + 2 * n
  else endBase p + 2 * n

theorem epiS_mono (p : Params) (c : Nat × Nat) (n : Nat) : epiS p c n + 1 < epiS p c (n + 1) := by
  have he := scanBase_le_endBase p
  unfold epiS startS
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have h2 : [25, 34, 36].getD 2 0 = 36 := rfl
    simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte, Nat.reduceLT, h2]
    split_ifs <;> simp only [scanBase] at he ⊢ <;> omega
  · split_ifs <;> simp only [scanBase] at he ⊢ <;> omega

theorem epiS_pos (p : Params) (c : Nat × Nat) (n : Nat) : 0 < epiS p c n := by
  unfold epiS startS
  split_ifs with h
  · rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · omega
  · simp [scanBase]
  · omega

/-! ## The startup of a warp other than warp 0 -/

/-- Whether a startup site is an election or an initialization (warp 0's). -/
@[expose] def isEI : Startup.Site → Bool
  | .elect _ | .init _ => true
  | _ => false

/-- **An election or initialization site holds a zero warp word.** -/
theorem ei_x3 {g : Nat} : ∀ k (s : Startup.D),
    Frame.stateAt (ctl p L) X g k = some (some (.inl s)) → isEI s.site = true →
    Arith32.scmpi .ne .b s.x3 0 = false := by
  intro k
  induction k with
  | zero =>
    intro s h hs
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h; cases hs
  | succ k ih =>
    intro s h hs
    rcases step_of h with ⟨-, h'⟩ | ⟨σ, e, hσ, -, hn⟩
    · exact ih s h' hs
    cases σ with
    | inr a => exact (br_next_inr_inl (d := a.2) hn).elim
    | inl s0 =>
    have hst := (br_next_inl_inl hn).1
    change Startup.succ L g s0 e = some (some s) at hst
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      simp only [Startup.succ] at hst
      split at hst
      · simp only [Startup.word32] at hst
        split at hst
        · simp only [Option.some.injEq] at hst
          subst hst
          rcases j with ⟨_ | _ | _ | j, hj⟩
          · cases hs
          · cases hs
          · simp only at hs ⊢
            split_ifs at hs ⊢ with hx
            · cases hs
            · simpa using hx
          · omega
        · cases hst
      · cases hst
    | elect j =>
      have hx0 := ih _ hσ rfl
      simp only [Startup.succ] at hst
      split at hst
      · simp only [Option.some.injEq] at hst
        subst hst
        split_ifs
        · exact hx0
        · simp only [Startup.afterBlock] at hs ⊢
          rw [hx0] at hs ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hx0
      · cases hst
    | init n =>
      have hx0 := ih _ hσ rfl
      simp only [Startup.succ] at hst
      split at hst
      · simp only [Option.some.injEq] at hst
        subst hst
        simp only [Startup.afterBlock] at hs ⊢
        rw [hx0] at hs ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hx0
      · simp only [Option.some.injEq] at hst
        subst hst; exact hx0
    | fence =>
      simp only [Startup.succ, Option.some.injEq] at hst
      subst hst; cases hs
    | bar =>
      simp only [Startup.succ, Option.some.injEq] at hst
      subst hst
      simp only [Startup.enterOf] at hs
      split_ifs at hs <;> cases hs
    | enter r => simp [Startup.succ] at hst

/-- **A lane of a warp other than warp 0 is never at an election or initialization site.** -/
theorem no_ei (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hw : warp L g ≠ 0) {s : Startup.D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) : isEI s.site = false := by
  cases hs : isEI s.site
  · rfl
  have hx := ei_x3 k s h hs
  have hW := (words hp hX hg h).2.2.1 (fun j hj => by rw [hj] at hs; cases hs)
  rw [hW] at hx
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  exfalso
  revert hx hw
  generalize warp L g = w at hw16 ⊢
  intro hw hx
  interval_cases w <;> first | exact hw rfl | exact absurd hx (by decide)

/-! ## The output warp's events -/

/-- An event that is no election, no warp barrier, and a full-mask ballot if a ballot. -/
@[expose] def okEv (e : Event) : Bool :=
  match e.kind with
  | .elect .. | .warpBar .. => false
  | .vote m _ _ => m == 2 ^ 32 - 1
  | _ => true

/-- Over events without elections and warp barriers, with full-mask ballots, the warp
collectives are the shuffles and ballots. -/
theorem counts_ok {l : List Event} (h : ∀ e ∈ l, okEv e = true) :
    l.countP isWarpColl = l.countP Execution.isShfl + l.countP TraceScan.isVoteE ∧
      l.countP Time.isVote = l.countP TraceScan.isVoteE := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e (List.mem_cons_self ..)
    simp only [List.countP_cons, h1, h2]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp_all [okEv, isWarpColl, Execution.isShfl, TraceScan.isVoteE, Time.isVote] <;>
      omega

theorem wc_ok {e : Event} (h : okEv e = true) :
    isWarpColl e = (Execution.isShfl e || TraceScan.isVoteE e) := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [okEv, isWarpColl, Execution.isShfl, TraceScan.isVoteE]

theorem ofWarp_epi {L : Launch} {g : Nat} (hp : Pre p L m)
    (hw : Role.ofWarp (warp L g) = .epilogue) : warp L g = 13 := by
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  revert hw
  generalize warp L g = w at hw16 ⊢
  intro hw
  interval_cases w <;> first | rfl | (simp [Role.ofWarp] at hw)

/-- **Every event of an output lane is `okEv`** (no undefined behaviour, a tracked machine). -/
theorem epi_okEv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g j : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .epilogue) {e : Event} (he : X.get (g, j) = some e) :
    okEv e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hnu
  obtain ⟨pc, kd⟩ := e
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by rw [ofWarp_epi hp hw]; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hσ
    have hE : Epilogue.Ev p L g d ⟨pc, kd⟩ := Epilogue.shape hp hat hc hf
    clear hf hc hat he hσ hnu
    cases kd
    all_goals try rfl
    all_goals (unfold Epilogue.Ev at hE; split at hE <;> simp_all [okEv, Epilogue.isStore])

/-- **The counts of an output lane**: its warp collectives are its shuffles and ballots, all
full-mask. -/
theorem epi_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .epilogue) (k : Nat) :
    ncoll X g k = TraceScan.shc X g k + TraceScan.vtc X g k ∧
      cnt X g k Time.isVote = TraceScan.vtc X g k := by
  refine counts_ok fun e he => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjl : j < (X.tr g).length := by
    have := List.length_take_le k (X.tr g); rw [List.length_take] at hj; omega
  refine epi_okEv hp hX ht hub hg hw (j := j) ?_
  rw [List.getElem_take]; exact List.getElem?_eq_getElem hjl

/-! ## The output warp's reference values at every state -/

/-- **The output lane's reference values hold at every role state**, the trace's end included
(WP1's `TraceScan.inv` covers the states before an event). -/
theorem fits_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S0) {g : Nat} (hg : g < L.threads)
    (hw : Role.ofWarp (warp L g) = .epilogue)
    (hrb : ∀ k, TraceSched.RecvBefore L X S0 g k) {k : Nat} {d : Epilogue.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩))) :
    TraceScan.Fits p L g d (TraceScan.shc X g k) (TraceScan.vtc X g k) := by
  rcases Nat.lt_or_ge k (X.tr g).length with hlt | hge
  · exact TraceScan.inv hp hX hI hS hg hw k d hk hσ hlt (hrb k)
  obtain ⟨k0, hk0, s0, e0, h1, h2, h3, hall⟩ := inr_entry (R := roleCtl p L) hσ
  rcases Nat.lt_or_ge (k0 + 1) k with hlt' | hle'
  · obtain ⟨d0, hd0⟩ := hall (k - 1) (by omega) (by omega)
    obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show k - 1 < (X.tr g).length by omega)
    have hF := TraceScan.inv hp hX hI hS hg hw (k - 1) d0 (by omega) hd0 (by omega) (hrb _)
    have hnu := Time.noUb_get hub he
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hd0
    have hev : Epilogue.Ev p L g d0 e := Epilogue.shape hp hat hc hf
    have hE := TraceScan.expect hp hI hS hg hw he hF (TraceScan.colls_eq X g (k - 1)) hev
      (fun _ => hrb _)
    have hσ' := hσ
    rw [show k = k - 1 + 1 by omega, Frame.stateAt_succ he, hd0] at hσ'
    obtain ⟨_, hn⟩ := br_next_inr_some (R := roleCtl p L) hσ'
    have h2' := TraceScan.fits_next hF hE hev hn
    have hs := countP_succ (X := X) he Execution.isShfl
    have hv := countP_succ (X := X) he TraceScan.isVoteE
    simp only [TraceScan.shc, TraceScan.vtc] at h2' ⊢
    rw [show k = k - 1 + 1 by omega, hs, hv]
    exact h2'
  · obtain rfl : k = k0 + 1 := by omega
    rw [h3] at hσ
    simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hσ
    subst hσ
    obtain ⟨hs3, hv0⟩ := TraceScan.entry_counts hp hX hg h1 h2 h3
    rw [hs3, hv0]
    exact ⟨rfl, rfl⟩

/-! ## The lengths of the passes -/

section Pass
open TraceScan
variable {c : Nat} {late : Bool}

theorem pl_vote (hp : Pre p L m) {R : Nat} (hE : End p c late R)
    (hv : Arith32.scmp .ge .s (gxv p c late R) (Epilogue.batchOf p late) = false) :
    passLen p c late = 7 * (R + 1) + 1 + selN (balv p c late R) := by
  obtain rfl := (endR_eq hp hE).symm
  simp [passLen, votes, hv]; omega

theorem pl_novote (hp : Pre p L m) {R : Nat} (hE : End p c late R)
    (hv : Arith32.scmp .ge .s (gxv p c late R) (Epilogue.batchOf p late) = true) :
    passLen p c late = 7 * (R + 1) := by
  obtain rfl := (endR_eq hp hE).symm
  simp [passLen, votes, hv]

theorem pl_reached (hp : Pre p L m) {r : Nat} (hR : Reached p c late r) :
    7 * (r + 1) ≤ passLen p c late := by
  have h := hR.le_end (end_endR hp (c := c) (late := late))
  unfold passLen; split <;> omega

theorem pl_start2 (hp : Pre p L m) {n0 v0 : Nat} (hP : PassStart p c true n0 v0) :
    n0 + v0 = 3 + passLen p c false := by
  simp only [PassStart, ↓reduceIte] at hP
  obtain ⟨R, bal, hpk, rfl, rfl⟩ := hP
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hpk
  rw [pl_vote hp hpk.1 hpk.2.2.1]
  omega

theorem pl_start1 {n0 v0 : Nat} (hP : PassStart p c false n0 v0) : n0 = 3 ∧ v0 = 0 := by
  simpa [PassStart] using hP

end Pass

/-! ## The output warp's times against its schedule -/

theorem passTime_eq (b n : Nat) (h : 1 ≤ b) :
    passTime b n true = b + 2 * n ∧ passTime b n false + 1 = b + 2 * n := by
  unfold passTime; simp; omega

/-- A scan site's time is the schedule at its collective, or before it. -/
theorem pass_vs (p : Params) (key : Nat × Nat) (late coll : Bool) (N : Nat)
    (hN : (late = false ∧ 3 ≤ N ∧ N < 3 + TraceScan.passLen p key.1 false) ∨
      (late = true ∧ 3 + TraceScan.passLen p key.1 false ≤ N)) :
    (coll = true → passTime (if late then endBase p else scanBase) N coll = epiS p key N) ∧
      (coll = false → passTime (if late then endBase p else scanBase) N coll < epiS p key N) := by
  have hb := scanBase_le_endBase p
  have hs : 1 ≤ scanBase := by simp [scanBase]
  rcases hN with ⟨rfl, h3, hlt⟩ | ⟨rfl, hge⟩
  · have := passTime_eq scanBase N hs
    simp only [epiS, show ¬ N < 3 by omega, hlt, ↓reduceIte, Bool.false_eq_true]
    constructor <;> intro h <;> subst h <;> omega
  · have := passTime_eq (endBase p) N (by omega)
    simp only [epiS, show ¬ N < 3 by omega, show ¬ N < 3 + TraceScan.passLen p key.1 false by
      omega, ↓reduceIte]
    constructor <;> intro h <;> subst h <;> omega

theorem tail_coll : ∀ s : Epilogue.Site, Out.tail s = true → Out.coll s = false := by
  intro s; cases s <;> simp [Out.tail, Out.coll, Epilogue.Site.shfl, Epilogue.Site.ballot]

theorem tailOff_lt (s : Epilogue.Site) : Out.tailOff s < 18 := by
  cases s <;> simp only [Out.tailOff] <;> omega

/-- **An output-lane state's time against the schedule**, from its reference values. -/
theorem epi_site_time (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (gh : Ghost)
    (hgh : gh Execution.isShfl + gh Time.isVote = ns + nv) :
    (Out.coll d.site = true → Out.time p d gh = epiS p (wkey L g) (ns + nv)) ∧
      (Out.coll d.site = false → Out.time p d gh < epiS p (wkey L g) (ns + nv)) := by
  have hc : (wkey L g).1 = g / L.block := rfl
  have hb := scanBase_le_endBase p
  -- a scan site: its time is `passTime` of its pass
  have scan : ∀ (late : Bool), d.site ≠ .start → Out.tail d.site = false →
      Out.late d.site = late →
      ((late = false ∧ 3 ≤ ns + nv ∧ ns + nv < 3 + TraceScan.passLen p (g / L.block) false) ∨
        (late = true ∧ 3 + TraceScan.passLen p (g / L.block) false ≤ ns + nv)) →
      (Out.coll d.site = true → Out.time p d gh = epiS p (wkey L g) (ns + nv)) ∧
      (Out.coll d.site = false → Out.time p d gh < epiS p (wkey L g) (ns + nv)) := by
    intro late h1 h2 h3 hN
    have := pass_vs p (wkey L g) late (Out.coll d.site) (ns + nv) (by rw [hc]; exact hN)
    simp only [Out.time, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, hgh]
    exact this
  have tail : Out.tail d.site = true → ∀ R bal, TraceScan.ChosenVals p (g / L.block) R bal d ns nv →
      (Out.coll d.site = true → Out.time p d gh = epiS p (wkey L g) (ns + nv)) ∧
      (Out.coll d.site = false → Out.time p d gh < epiS p (wkey L g) (ns + nv)) := by
    intro ht R bal hC
    obtain ⟨hA, rfl, rfl⟩ := hC
    obtain ⟨rfl, rfl, -⟩ := TraceScan.picked_eq hp hA.1
    have hl := pl_vote hp hA.1.1 hA.1.2.2.1
    have hs : d.site ≠ .start := fun h => by rw [h] at ht; cases ht
    have hcoll : Out.coll d.site = false := tail_coll d.site ht
    have ho : Out.tailOff d.site < 18 := tailOff_lt d.site
    refine ⟨fun h => (by rw [hcoll] at h; cases h), fun _ => ?_⟩
    simp only [Out.time, hs, ht, ↓reduceIte, epiS, hc]
    split_ifs <;> simp only [endBase, span] at * <;> omega
  obtain ⟨site, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases site with
  | start =>
    obtain ⟨rfl, rfl⟩ := hF
    have hP := pl_reached hp (c := g / L.block) (late := false) (r := 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    simp only [Out.time, ↓reduceIte, epiS, hc]
    split_ifs <;> simp only [scanBase] at * <;> omega
  | word k | down k | total k | up k _ =>
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -⟩ := hF
    refine scan k.late (by simp) rfl rfl ?_
    cases hk : k.late
    · rw [hk] at hP; obtain ⟨h0, h1⟩ := pl_start1 hP
      have hR1 : TraceScan.Reached p (g / L.block) false r := hk ▸ hR.1
      have := pl_reached hp hR1
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · rw [hk] at hP; have := pl_start2 hp hP; exact Or.inr ⟨rfl, by omega⟩
  | vote late =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -⟩ := hF
    refine scan late (by simp) rfl rfl ?_
    cases late
    · obtain ⟨h0, h1⟩ := pl_start1 hP
      have := pl_vote hp hE.1 hE.2.2.2.2
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · have := pl_start2 hp hP; exact Or.inr ⟨rfl, by omega⟩
  | pre late =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -, -, -⟩ := hF
    refine scan late (by simp) rfl rfl ?_
    cases late
    · obtain ⟨h0, h1⟩ := pl_start1 hP
      have := pl_vote hp hE.1 hE.2.2.2.2
      have := TraceScan.selN_pos (TraceScan.balv p (g / L.block) false R)
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · have := pl_start2 hp hP; exact Or.inr ⟨rfl, by omega⟩
  | tiles late =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -, hB, -⟩ := hF
    simp only at hns hB
    refine scan late (by simp) rfl rfl ?_
    cases late
    · obtain ⟨h0, h1⟩ := pl_start1 hP
      have := pl_vote hp hE.1 hE.2.2.2.2
      have hbq := hB.unique (TraceScan.balOf_balv R)
      rw [← hbq] at this
      have := TraceScan.selN_pos bal
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · have := pl_start2 hp hP; exact Or.inr ⟨rfl, by omega⟩
  | q0 | q1 | ready st | store st b | commit st | drain st | free st =>
    first
      | (obtain ⟨R, bal, hC⟩ := hF; exact tail rfl R bal hC)
      | (obtain ⟨R, bal, hC, -⟩ := hF; exact tail rfl R bal hC)
  | exit late =>
    obtain ⟨n0, v0, hP, R, hE, hcase⟩ := hF
    cases late
    · obtain ⟨h0, h1⟩ := pl_start1 hP
      have hN : ns + nv = 3 + TraceScan.passLen p (g / L.block) false := by
        rcases hcase with ⟨hv, hns, hnv⟩ | ⟨b, hB, hv, hns, hnv, -⟩
        · rw [pl_novote hp hE hv]; omega
        · rw [pl_vote hp hE hv, ← hB.unique (TraceScan.balOf_balv R)]; omega
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have := passTime_eq scanBase (ns + nv) (by simp [scanBase])
      simp only [Out.time, Out.tail, Out.late, Out.coll, Epilogue.Site.shfl,
        Epilogue.Site.ballot, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Bool.or_false, hgh,
        epiS, hc]
      rw [hN] at this ⊢
      split_ifs <;> simp only [endBase, tailBase, clk, pipeBase, primeBase, scanBase] at * <;>
        omega
    · have := pl_start2 hp hP
      refine scan true (by simp) rfl rfl (Or.inr ⟨rfl, ?_⟩)
      rcases hcase with ⟨-, hns, hnv⟩ | ⟨b, -, -, hns, hnv, -⟩ <;> omega

/-! ## The output warp's warp schedule: site predicate and times -/

/-- The output lane's collective sites: the startup's shuffles and the scan's shuffles and
ballots. -/
@[expose] def epiC (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Bool
  | .inl s => match s.site with | .sh _ => true | _ => false
  | .inr ⟨.epilogue, d⟩ => Out.coll (Epilogue.D.site d)
  | .inr _ => false

/-- No ballot before a startup state's event. -/
theorem start_vtc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) : TraceScan.vtc X g k = 0 := by
  have h := TraceStart.start_countP hp hX hg hσ TraceScan.isVoteE
    (fun j e _ hK => by
      rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [TraceScan.isVoteE, h])
    (fun e x h => by simp [TraceScan.isVoteE, h])
  have := countP_mono (X := X) (g := g) TraceScan.isVoteE (show k ≤ k + 1 by omega)
  simp only [TraceScan.vtc]; omega

/-- The epilogue group: the output warp's lanes. -/
abbrev EpiGrp (L : Launch) (g : Nat) : Prop := Role.ofWarp (warp L g) = .epilogue

theorem epiGrp_closed {g h : Nat} (hw : SameWarp L g h) (hG : EpiGrp L g) : EpiGrp L h := by
  have : warp L h = warp L g := hw.2.symm
  simp only [EpiGrp, this]; exact hG

/-- **`WarpSched.time` of the output warp**: from WP1's reference values (`TraceScan.Fits`),
under the scheduled words (`RecvBefore`) and the launch's cu_q words (`InputWords`). -/
theorem epi_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0)
    {g k : Nat} (hg : g < L.threads) (hw : EpiGrp L g)
    (hrb : ∀ k, TraceSched.RecvBefore L X S0 g k) {σ : (ctl p L g).D}
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (epiC p L g σ = true → Time.time p L g (σ, cnt X g k) = epiS p (wkey L g) (ncoll X g k)) ∧
    (epiC p L g σ = false → Time.time p L g (σ, cnt X g k) < epiS p (wkey L g) (ncoll X g k)) := by
  obtain ⟨hnc, hvote⟩ := epi_counts hp hX ht hub hg hw k
  rcases σ with s | ⟨i, d⟩
  · have hv0 := start_vtc hp hX hg hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by rw [ofWarp_epi hp hw]; omega) hσ
    have hP0 := pl_reached hp (c := g / L.block) (late := false) (r := 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    have hP : 7 ≤ TraceScan.passLen p (g / L.block) false := by omega
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      refine ⟨fun _ => ?_, fun h => by simp [epiC] at h⟩
      simp only [Time.time, startTime]
      rw [hnc, show TraceScan.shc X g k = j.val from hs, hv0]
      fin_cases j <;> simp [epiS, startS, Startup.Site.pc]
    | elect j => cases hei
    | init n => cases hei
    | fence | bar =>
      have hs := TraceScan.start_shc hp hX hg k _ hσ (fun j h => by cases h)
      refine ⟨fun h => by simp [epiC] at h, fun _ => ?_⟩
      simp only [Time.time, startTime, hnc, hs, hv0, epiS, startS, wkey]
      simp [scanBase, Startup.Site.pc, show 0 < TraceScan.passLen p (g / L.block) false by omega]
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    have hF := fits_at hp hX hub hI hS hg hw hrb hk hσ
    have hT := epi_site_time hp hF (cnt X g k) (by
      rw [hvote]; rfl)
    rw [hnc]
    exact hT

/-- **`WarpSched.ev` of the output warp**: an event is a warp collective exactly at a
collective site. -/
theorem epi_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    (hw : EpiGrp L g) {σ : (ctl p L g).D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) (he : X.get (g, k) = some e) :
    isWarpColl e = epiC p L g σ := by
  have hnu := Time.noUb_get hub he
  have hok := epi_okEv hp hX ht hub hg hw he
  obtain ⟨pc, kd⟩ := e
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by rw [ofWarp_epi hp hw]; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hσ
    have hE : Epilogue.Ev p L g d ⟨pc, kd⟩ := Epilogue.shape hp hat hc hf
    obtain ⟨h1, h2⟩ := TraceScan.ev_counts hE
    simp only [epiC, Out.coll]
    rw [wc_ok hok]
    have e1 : Execution.isShfl ⟨pc, kd⟩ = d.site.shfl := by
      simp only [TraceScan.sh] at h1
      revert h1; generalize Execution.isShfl ⟨pc, kd⟩ = a; generalize d.site.shfl = b
      cases a <;> cases b <;> simp
    have e2 : TraceScan.isVoteE ⟨pc, kd⟩ = d.site.ballot := by
      simp only [TraceScan.vt] at h2
      revert h2; generalize TraceScan.isVoteE ⟨pc, kd⟩ = a; generalize d.site.ballot = b
      cases a <;> cases b <;> simp
    rw [e1, e2]

/-! ## The startup's first collective -/

private theorem shflTmpl_cases (L : Launch) (g : Nat) (t : TState) (mode : ShflMode) (d : Nat)
    (p : Option Nat) (a b c mask : Opnd) :
    (∃ f, shflTmpl L g t mode d p a b c mask = .ub f) ∨
      ∃ s, tmplShape (shflTmpl L g t mode d p a b c mask) = some s := by
  unfold shflTmpl
  split
  · split_ifs <;> simp [tmplShape]
  all_goals simp

/-- The first startup site's template is a shuffle or undefined behaviour. -/
private theorem sh0_tmpl (L : Launch) (g : Nat) (t : TState) :
    (∃ f, eventTmpl Assumptions.all L g t Cert.Shard0.instr_shfl_0.op = .ub f) ∨
      ∃ s, tmplShape (eventTmpl Assumptions.all L g t Cert.Shard0.instr_shfl_0.op) = some s := by
  have h : eventTmpl Assumptions.all L g t Cert.Shard0.instr_shfl_0.op =
      shflTmpl L g t .idx 2535 none (.reg 1665) (.imm 0) (.imm 31) (.imm (-1)) := rfl
  rw [h]; exact shflTmpl_cases L g t _ _ _ _ _ _ _

/-- **A released lane of a maximal execution does not reach undefined behaviour by local
steps.** -/
theorem no_ub_reach (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} (hg : g < L.threads)
    (hrel : Step.Released L X g) {t t1 : TState}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1) {f : Fault}
    (hf : out kernel Assumptions.all L g t1 = .ev (.ub f)) : False := by
  have hX := hmax.1
  obtain ⟨Y, hY, hle2, hsz⟩ := Step.plain_counted_extension hX hg (.inr (launched hX g)) hrel
    hrun hl (o := none) ⟨_, hf, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
    (hX.tmemPairResult.snoc_not_wr nofun) (V5.Descent.wf_snoc_q wfQuiet hX rfl rfl)
  have := hmax.2 Y hY hle2
  omega

/-- **`WarpLag.start`**: a pending lane without events joins the startup's first shuffle. -/
theorem start_joins (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (h0 : X.tr g = []) :
    ∃ pc s, JoinsAt L X g pc s := by
  have hX := hmax.1
  have hg := hpd.1
  have hrel : Step.Released L X g := Step.Released.of_get fun q hq => by
    simp [Execution.get, h0] at hq
  have hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (ctl p L g).init) := by
    rw [h0]; exact Frame.stateAt_zero
  obtain ⟨t, t1, hrun, hl, hk⟩ :=
    V5.Descent.site_next (C := ctl p L) (fun g hg => ctl_sound hp hg) hX hub hpd hσ
  rcases hk with ⟨f, hout⟩ | ⟨-, -, ins, hc, hout⟩
  · exact (no_ub_reach hmax hg hrel hrun hl hout).elim
  have hins : ins = Cert.Shard0.instr_shfl_0 :=
    Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0)
  subst hins
  rcases sh0_tmpl L g t1 with ⟨f, hf⟩ | ⟨s, hs⟩
  · rw [hf] at hout; exact (no_ub_reach hmax hg hrel hrun hl hout).elim
  · exact ⟨t1.pc, s, hpd, hrel, t, t1, _, hrun, hl, hout, rfl, hs⟩

/-! ## Uniform register requests -/

/-- The roles' rows (`Facts.RoleFacts`) from the thread facts and tracking. -/
theorem wl_roleFacts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) : Facts.RoleFacts p L X where
  ld b := TraceLoader.rows hp hX b
  mma := TraceMma.rows hp hX ht
  soft := TraceSoft.rows p hp hX ht
  corr := TraceCorr.rows_of hp hX ht fun hg _ he => hf.sched.ldst_shape hg he
  epi := TraceEpi.rows hp hX ht

/-- A role's first state is at one pc for all threads. -/
private theorem init_pc (g h : Nat) (r : Role) :
    (roleCtl p L g r).pc (roleCtl p L g r).init = (roleCtl p L h r).pc (roleCtl p L h r).init := by
  cases r <;> rfl

/-- **A register request is the first event of the thread's role**: it is made at the role's
first state, entered at the event before it from a startup state. -/
theorem req_entry (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hr : Facts.RoleFacts p L X)
    {g i pc n inst : Nat} {inc : Bool} (hg : g < L.threads)
    (he : SetMaxNReg.Request X (g, i) pc inc n inst) :
    ∃ k0 s, i = k0 + 1 ∧ Frame.stateAt (ctl p L) X g k0 = some (some (.inl s)) ∧
      Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨Role.ofWarp (warp L g),
        (roleCtl p L g (Role.ofWarp (warp L g))).init⟩)) := by
  have he' : X.get (g, i) = some ⟨pc, .setMaxReg inc n inst⟩ := he
  rcases Facts.dispatch hp hX ht he' (fun _ h => by cases h) with hs | hq
  · rcases TraceStart.start_kind hp hX hg he' (fun _ h => by cases h) hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  have hfirst := ((Facts.rows_of hp hr g).reg hg hq he' rfl).1
  obtain ⟨-, d, hd⟩ := hq
  obtain ⟨k0, hk0, s, e, h1, -, h3, -⟩ := inr_entry (R := roleCtl p L) hd
  have hk : k0 + 1 = i := by
    by_contra hne
    exact hfirst (k0 + 1) (by omega) ⟨rfl, _, h3⟩
  subst hk
  exact ⟨k0, s, rfl, h1, h3⟩

/-- **A register request is at the first state of the thread's role.** -/
private theorem req_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hr : Facts.RoleFacts p L X)
    {g i pc n inst : Nat} {inc : Bool} (hg : g < L.threads)
    (he : SetMaxNReg.Request X (g, i) pc inc n inst) :
    pc = (roleCtl p L g (Role.ofWarp (warp L g))).pc
      (roleCtl p L g (Role.ofWarp (warp L g))).init := by
  obtain ⟨-, -, -, -, h3⟩ := req_entry hp hX ht hr hg he
  exact Frame.event_pc_of_noUb (C := ctl p L) (fun g hg => ctl_sound hp hg) hX he h3 (.inr hub)

/-- **Uniform register requests**: two lanes of a warp make their requests of one ordinal at one
pc with one payload. -/
theorem req_uniform (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {g h i j pc pc' : Nat} {inc inc' : Bool} {n n' inst inst' : Nat} (hw : SameWarp L g h)
    (hi : SetMaxNReg.Request X (g, i) pc inc n inst)
    (hj : SetMaxNReg.Request X (h, j) pc' inc' n' inst')
    (_ho : SetMaxNReg.ordinal X (g, i) = SetMaxNReg.ordinal X (h, j)) :
    pc = pc' ∧ inc = inc' ∧ n = n' := by
  have hr := wl_roleFacts hp hX ht hf
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hww : warp L h = warp L g := hw.2.symm
  refine ⟨?_, ?_⟩
  · rw [req_pc (inc := inc) hp hX ht hub hr hg hi, req_pc (inc := inc') hp hX ht hub hr hh hj,
      hww]
    exact init_pc g h _
  · have hw4 : Iface.warp L g / 4 = Iface.warp L h / 4 := by
      show warp L g / 4 = warp L h / 4
      rw [hww]
    exact hf.sched.reg_uniform hg hh hw.1.2.2 hw4 hi hj rfl rfl

/-! ## `WarpLag` from the roles' group lags -/

/-- The lanes of role `r`'s warps. -/
abbrev RoleGrp (L : Launch) (r : Role) (g : Nat) : Prop := Role.ofWarp (warp L g) = r

theorem roleGrp_closed {r : Role} {g h : Nat} (hw : SameWarp L g h) (hG : RoleGrp L r g) :
    RoleGrp L r h := by
  have : warp L h = warp L g := hw.2.symm
  simp only [RoleGrp, this]; exact hG

/-- **`NextColl.WarpLag`** from the recorded static parts of the warps' collectives and the
group lag of each role (`GroupLag` of the lanes of the role's warps); the startup's first
collective and the uniform register requests are proved here. -/
theorem warpLag (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X)
    (hrec : WarpRec (ctl p L) X (wkey L))
    (hsoft : GroupLag p L X (RoleGrp L .softmax))
    (hcorr : GroupLag p L X (RoleGrp L .correction))
    (hmma : GroupLag p L X (RoleGrp L .mma))
    (hepi : GroupLag p L X (RoleGrp L .epilogue))
    (hld : ∀ b, GroupLag p L X (RoleGrp L (.loader b))) :
    WarpLag p L X := by
  refine warpLag_of hp hmax ht hub hrec (fun hpd h0 => start_joins hp hmax hub hpd h0)
    (fun hw hi hj ho => req_uniform hp hmax.1 ht hub hf hw hi hj ho) fun g hg => ?_
  refine ⟨RoleGrp L (Role.ofWarp (warp L g)), rfl, ?_⟩
  have hw16 : warp L g < 16 := by
    have := Nat.mod_lt g (show 0 < L.block by rw [hp.block]; omega)
    unfold warp; rw [hp.block] at this ⊢; omega
  generalize warp L g = w at hw16 ⊢
  unfold Role.ofWarp
  split_ifs
  all_goals first | exact hsoft | exact hcorr | exact hmma | exact hepi | exact hld _ | omega

/-! ## The output warp's group lag -/

/-- An event that is no `tcgen05` event and no `bar.arrive`. -/
@[expose] def epiK (e : Event) : Bool :=
  match e.kind with
  | .tc _ => false
  | .bar _ _ .arrive => false
  | _ => true

/-- **No output lane makes a `tcgen05` event or a `bar.arrive`.** -/
theorem epi_epiK (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g j : Nat} (hg : g < L.threads)
    (hw : EpiGrp L g) {e : Event} (he : X.get (g, j) = some e) : epiK e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hnu
  obtain ⟨pc, kd⟩ := e
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (by rw [ofWarp_epi hp hw]; omega) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hσ
    have hE : Epilogue.Ev p L g d ⟨pc, kd⟩ := Epilogue.shape hp hat hc hf
    clear hf hc hat he hσ hnu
    cases kd
    all_goals try rfl
    all_goals (unfold Epilogue.Ev at hE; split at hE <;> simp_all [Epilogue.isStore])

/-- At the output warp's first state a lane makes its register request. -/
private theorem epi_init_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X h j =
      some (some (.inr ⟨.epilogue, (roleCtl p L h .epilogue).init⟩)))
    (he : X.get (h, j) = some e) : SetMaxNReg.isRequest e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hnu hσ
  have hE : Epilogue.Ev p L h (roleCtl p L h .epilogue).init e := Epilogue.shape hp hat hc hf
  obtain ⟨inc, n, inst, hk⟩ := hE
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rfl

/-- An output lane at a role state before its trace's end has made its register request. -/
private theorem epi_role_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h j : Nat} (hh : h < L.threads) (hG : EpiGrp L h) {i : Role}
    {d : (roleCtl p L h i).D} (hσ : Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)))
    (hj : j < (X.tr h).length) : 0 < (X.tr h).countP SetMaxNReg.isRequest := by
  have hi := no_stub hp hX hh hσ
  rw [hG] at hi
  subst hi
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show k0 + 1 < (X.tr h).length by omega)
  have hq := epi_init_req hp hX hub h3 he'
  exact List.countP_pos_iff.mpr ⟨e', List.mem_of_getElem? he', hq⟩

/-- **An output lane without a register request** has not exited and is no later than the
first scan's base. -/
private theorem epi_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {h : Nat} (hh : h < L.threads)
    (hG : EpiGrp L h) (h0 : (X.tr h).countP SetMaxNReg.isRequest = 0) :
    (∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) ∧ threadTime (timed p L) X h ≤ scanBase := by
  have hnr : ∀ {j i} {d : (roleCtl p L h i).D},
      Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)) → j < (X.tr h).length →
      False := fun hσ hj => by
    have := epi_role_req hp hX hub hh hG hσ hj; omega
  refine ⟨fun k pc hk => ?_, ?_⟩
  · have hnu := Time.noUb_get hub hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨σ, hσ⟩ := followed hp hX ht hk hnu
    rcases σ with s | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnr hσ hkl
  · rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hi := no_stub hp hX hh hσ
        rw [hG] at hi
        subst hi
        obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
        rcases Nat.lt_or_ge (k0 + 1) (X.tr h).length with hlt | hge
        · exact (hnr h3 hlt).elim
        · have hk' : k0 + 1 = (X.tr h).length := by omega
          rw [hk'] at h3
          rw [h3] at hσ
          simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            at hσ
          subst hσ
          simp [Time.time, roleTime, Out.time]
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hl : 0 < (X.tr h).length := by
          rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
          · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
          · exact h0
        exact (hnr hσ (by omega)).elim
    · rw [htt]; exact Nat.zero_le _

/-- **The output warp's blocked register requests**: a lane of the warp without a request is in
its startup or at the role's first state, before the blocked lane's next state. -/
theorem epi_reg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X) :
    BlockedLag p L X (RoleGrp L .epilogue) SetMaxNReg.isRequest (RegWait L X) := by
  intro g h hg hG _ _ hR hw hc
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR
  obtain ⟨k0, s, hk, h1, h3⟩ := req_entry hp hX ht (wl_roleFacts hp hX ht hf) hg hreq
  rw [hG] at h3
  have hreq' : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlt : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hreq').1
  have hzero : ((X.tr g).take ((X.tr g).length - 1)).countP SetMaxNReg.isRequest = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [SetMaxNReg.isRequest, h]
    · simp [SetMaxNReg.isRequest, hx]
  rw [hzero] at hc
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨hnx, hth⟩ := epi_quiet hp hX ht hub hh (roleGrp_closed hw hG) (by omega)
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  -- the blocked lane's state after its request
  have hshc : 3 ≤ cnt X g (X.tr g).length Execution.isShfl := by
    obtain ⟨e0, he0⟩ := get_of_lt (X := X) (g := g)
      (show k0 < (X.tr g).length by omega)
    have h3' : Frame.stateAt (ctl p L) X g (k0 + 1) = some (some (.inr ⟨.epilogue,
        (roleCtl p L g .epilogue).init⟩)) := by rw [← hk]; exact h3
    have := (TraceScan.entry_counts hp hX hg h1 he0 h3').1
    have hm := countP_mono (X := X) (g := g) Execution.isShfl
      (show k0 + 1 ≤ (X.tr g).length by omega)
    simp only [TraceScan.shc] at this
    simp only [cnt]; omega
  have hnext : ∃ d' : Epilogue.D, Frame.stateAt (ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.epilogue, d'⟩)) ∧
        scanBase + 5 ≤ Out.time p d' (cnt X g (X.tr g).length) := by
    refine ⟨?d, ?a, ?b⟩
    case a =>
      rw [show (X.tr g).length = (X.tr g).length - 1 + 1 by omega, Frame.stateAt_succ hreq', h3]
      rfl
    case b =>
      simp only
      split_ifs <;> simp [Out.time, Out.tail, Out.late, Out.coll, passTime,
        Epilogue.Site.shfl, Epilogue.Site.ballot, Epilogue.Scan.late] <;> omega
  obtain ⟨d', hd', hb⟩ := hnext
  rw [threadTime_of hd']
  simp only [Time.time, roleTime]
  omega

/-- **The output warp's group lag** from its warp schedule: it makes no `tcgen05` event and no
`bar.arrive`, and its blocked register requests are `epi_reg`. -/
theorem epiGroupLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hcoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L .epilogue) isC S ∧ ∀ c n, 0 < S c n) :
    GroupLag p L X (RoleGrp L .epilogue) where
  closed := roleGrp_closed
  coll := hcoll
  reg := epi_reg hp hX ht hub hf
  tc := fun hg hG _ _ hW _ _ => by
    obtain ⟨k, ⟨e, he, hce⟩, -⟩ := hW
    have := epi_epiK hp hX ht hub hg hG he
    obtain ⟨pc, kd, rfl⟩ := isTcColl_tc hce
    simp [epiK] at this
  bar := by
    intro _ _ _ hg hG _ _ hW _ _
    obtain ⟨pc, cnt, he⟩ := hW
    have := epi_epiK hp hX ht hub hg hG he
    simp [epiK] at this
  shape := fun hg hG he => by
    have := epi_epiK hp hX ht hub hg hG he
    simp [epiK] at this

/-! ## The output warp's warp schedule from the site-shape facts -/

/-- **The schedule-free fields of a warp schedule** (`WarpSched.{stop, tmpl, same, rel, exit}`):
the facts about the lanes' end states and sites that the time table does not decide. -/
structure WarpSchedRest (p : Params) (L : Launch) (X : Execution) (Grp : Nat → Prop)
    (isC : ∀ g, (ctl p L g).D → Bool) : Prop where
  stop : ∀ {g : Nat}, g < L.threads → Grp g → Frame.Pending L X g →
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none
  tmpl : ∀ {g : Nat} {σ : (ctl p L g).D} {t : TState} {ins : Instr}, g < L.threads → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) → (ctl p L g).AtD σ t →
    (ctl p L g).inv σ → kernel.code[(ctl p L g).pc σ]? = some ins →
    (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true → isC g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full
  same : ∀ {g h : Nat} {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr},
    SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
    Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ) →
    isC g σ = true → isC h τ = true →
    ncoll X g (X.tr g).length = ncoll X h (X.tr h).length →
    (ctl p L g).AtD σ t → (ctl p L h).AtD τ t' → kernel.code[(ctl p L g).pc σ]? = some ins →
    (ctl p L g).inv σ → (ctl p L h).inv τ →
    (∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f) →
    (∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
      ∀ f, eventTmpl Assumptions.all L h t' ins'.op ≠ .ub f) →
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op)
  rel : ∀ {g h : Nat} {σ : (ctl p L g).D} {τ : (ctl p L h).D}, SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
    Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ) →
    isC g σ = true → isC h τ = true →
    ncoll X g (X.tr g).length = ncoll X h (X.tr h).length →
    Step.Released L X g → Step.Released L X h
  exit : ∀ {g h j pc : Nat} {σ : (ctl p L g).D}, SameWarp L g h → Grp g →
    Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) → isC g σ = true →
    X.get (h, j) = some ⟨pc, .exit⟩ → ncoll X g (X.tr g).length < ncoll X h (X.tr h).length

/-- **The output warp's warp schedule** (`epiS`, collective sites `epiC`) from its schedule-free
fields, under WP1's scan premises (`InputWords`, `EpiSched`, `RecvBefore`). -/
theorem epiSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S0 : TraceSched.CollSched L}
    (hI : TraceScan.InputWords p X) (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k)
    (hR : WarpSchedRest p L X (RoleGrp L .epilogue) (epiC p L)) :
    WarpSched p L X (RoleGrp L .epilogue) (epiC p L) (epiS p) where
  mono c n := by have := epiS_mono p c n; omega
  ev hg hG hσ he := epi_ev hp hX ht hub hg hG hσ he
  time hg hG hk hσ := epi_time hp hX ht hub hI hS hg hG (hrb _ hg) hk hσ
  stop := hR.stop
  tmpl := hR.tmpl
  same := hR.same
  rel := hR.rel
  exit := hR.exit

/-- **The output warp's group lag** from WP1's scan premises and the schedule-free fields of its
warp schedule. -/
theorem epiGroupLag' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S0 : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S0)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S0 g k)
    (hR : WarpSchedRest p L X (RoleGrp L .epilogue) (epiC p L)) :
    GroupLag p L X (RoleGrp L .epilogue) :=
  epiGroupLag hp hX ht hub hf ⟨epiC p L, epiS p, epiSched hp hX ht hub hI hS hrb hR, epiS_pos p⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.NextLag
