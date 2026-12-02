-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TimeLag
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5

public section

/-! # The lag of the CTA barriers (`Ref/TimeBar.lean`)

`Iface.BarLag` for `TmlFa4Fwd`'s time table, barrier by barrier:

* a barrier no warp takes part in (`barGroup id = ∅`) has no blocked waiter
  (`SchedFacts.bar_group`);
* barrier 0 (`barLag0`): every barrier-0 event is the startup's (the roles' rows,
  `roleFacts_of`), so `Time.barStart_lag` applies;
* barrier 2 (`barLagTmem`): at a waiter's first `bar.sync 2` the waiter is past the first
  barrier-2 site (`scanBase + 3`), and a participant (warps 0-12) without a barrier-2 event is at
  most at it (`b2_table`, from the roles' ledgers) and has not exited; the late case (the MMA
  warp's second `bar.sync 2`) is the premise `Bar2Late`;
* the statistics barriers 3-10 and the softmax stage barriers 11 and 12: the per-barrier lag
  `BarIdLag` (premises of `barLag_of_ids` and `barLag`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The roles' rows** from the thread facts and tracking (`Facts.RoleFacts`). -/
theorem roleFacts_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) : Facts.RoleFacts p L X where
  ld b := TraceLoader.rows hp hX b
  mma := TraceMma.rows hp hX ht
  soft := TraceSoft.rows p hp hX ht
  corr := TraceCorr.rows_of hp hX ht fun hg _ he => hf.sched.ldst_shape hg he
  epi := TraceEpi.rows hp hX ht

/-- **The lag of CTA barrier `id`** under `TmlFa4Fwd`'s time table (`Iface.BarLag.lag` for one
barrier). -/
@[expose] def BarIdLag (p : Params) (L : Launch) (X : Execution) (id : Nat) : Prop :=
  ∀ {g pc} {cnt : Option Nat}, ¬ HasUb X → g < L.threads → Frame.Pending L X g →
    ¬ Step.Released L X g → 0 < (X.tr g).length →
    X.IsBarrier (g, (X.tr g).length - 1) id cnt pc → ∀ y, y < L.block →
    y / 32 ∈ Iface.barGroup id →
    (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g

/-- **Barrier 0's lag.** -/
theorem barLag0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) :
    BarIdLag p L X Iface.barStart :=
  fun hub hg _ _ hlen hlast _ hy _ hc =>
    barStart_lag hp hX ht (roleFacts_of hp hX ht hf) hub hg hlen hlast hy hc

/-! ## Barrier 2 -/

private theorem b2_softLed {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (h : TraceSoft.Led z ldr d c) (h0 : c.T2 = 0) : d.site = .setmax ∨ d.site = .bar1 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [TraceSoft.Led, TraceSoft.Zero, TraceSoft.Rnd, TraceSoft.Fin'] at h <;>
    (try split at h) <;> (try split at h) <;> simp_all

private theorem b2_corrCnt {s : Correction.Site} {r : Nat}
    (h0 : TraceCorr.cnt s r .b2 = 0) : s = .setmax ∨ s = .bar1 := by
  cases s
  all_goals first
    | exact .inl rfl | exact .inr rfl
    | exact absurd h0 (by intro h; cases h)
    | (rename_i a; cases a <;> exact absurd h0 (by intro h; cases h))
    | (rename_i a; obtain ⟨_ | _ | _, ha⟩ := a <;>
        first | omega | exact absurd h0 (by intro h; cases h))
    | (rename_i a b; obtain ⟨_ | _ | _, ha⟩ := a <;>
        first | omega | exact absurd h0 (by intro h; cases h))
    | (rename_i a b c; obtain ⟨_ | _ | _, ha⟩ := a <;>
        first | omega | exact absurd h0 (by intro h; cases h))
    | (rename_i a b; obtain ⟨_ | _ | _, ha⟩ := a <;> obtain ⟨_ | _ | _, hb⟩ := b <;>
        first | omega | exact absurd h0 (by intro h; cases h))

/-! ## Times around barrier 2's first arrival -/

private theorem b2_bases (p : Params) :
    scanBase + 16 ≤ primeBase p ∧ (∀ s o, scanBase + 16 ≤ clk p s o) ∧
      (∀ l o, scanBase + 16 ≤ endT p l o) ∧ scanBase + 16 ≤ endBase p - 1 := by
  have h1 : scanBase + 16 ≤ primeBase p := by unfold primeBase cmax scanBase; omega
  have h2 : ∀ s o, scanBase + 16 ≤ clk p s o := fun s o => by
    have := primeBase_le_clk p s o; omega
  have h3 : scanBase + 16 ≤ endBase p - 1 := by
    have := primeBase_le_clk p (bmax p + 1) 0
    unfold endBase tailBase; omega
  refine ⟨h1, h2, fun l o => ?_, h3⟩
  unfold endT doneBase
  split_ifs <;> omega

private theorem b2_pass (p : Params) (late coll : Bool) {c : Nat} (hc : 3 ≤ c) :
    scanBase + 4 ≤ passTime (if late then endBase p else scanBase) c coll := by
  have := (b2_bases p).2.2.2
  unfold passTime
  split_ifs <;> omega

private theorem b2_smTime {g : Nat} (d : Softmax.Control.D) (n : Ghost) :
    (d.site = .setmax → Sm.time p L g d n = scanBase) ∧
    (d.site = .bar1 → Sm.time p L g d n = scanBase + 3) ∧
    (d.site ≠ .setmax → d.site ≠ .bar1 → 3 ≤ n Execution.isShfl →
      scanBase + 4 ≤ Sm.time p L g d n) := by
  obtain ⟨h1, h2, h3, -⟩ := b2_bases p
  refine ⟨fun h => ?_, fun h => ?_, fun h1' h2' h3' => ?_⟩
  · simp [Sm.time, Sm.place, Sm.pre, Sm.endOff, h]
  · simp [Sm.time, Sm.place, Sm.pre, Sm.endOff, h]
  · unfold Sm.time
    split
    · exact le_trans (by omega) (h2 _ _)
    · split
      · omega
      · split
        · exact le_trans (by omega) (h3 _ _)
        · simp only [h1', h2', ↓reduceIte]; exact b2_pass p _ _ (by omega)

private theorem b2_crTime {g : Nat} (d : Correction.Control.D) (n : Ghost) :
    (d.site = .setmax → Cr.time p L g d n = scanBase) ∧
    (d.site = .bar1 → Cr.time p L g d n = scanBase + 3) ∧
    (d.site ≠ .setmax → d.site ≠ .bar1 → 3 ≤ n Execution.isShfl →
      scanBase + 4 ≤ Cr.time p L g d n) := by
  obtain ⟨h1, h2, h3, -⟩ := b2_bases p
  refine ⟨fun h => ?_, fun h => ?_, fun h1' h2' h3' => ?_⟩
  · simp [Cr.time, Cr.part, Cr.endOff, h]
  · simp [Cr.time, Cr.part, Cr.endOff, h]
  · unfold Cr.time
    split
    · exact le_trans (by omega) (h2 _ _)
    · split
      · exact le_trans (by omega) (h3 _ _)
      · simp only [h1', h2', ↓reduceIte]; exact b2_pass p _ _ (by omega)

private theorem b2_ord {s : Mma.Site} (h1 : s.pipe = false) (h2 : s.late = false) :
    s.ord = 0 := by
  cases s <;> simp_all [Mma.Site.ord, Mma.Site.pipe, Mma.Site.late]

private theorem b2_mmTime (d : Mma.D) (n : Ghost) :
    (d.site = .bar1 → Mm.time p d n = scanBase + 3) ∧
    (d.site ≠ .bar1 → 3 ≤ n Execution.isShfl → (d.site.pipe = false → d.site.late = false →
      d.v.ps = 0) → scanBase + 4 ≤ Mm.time p d n) := by
  obtain ⟨h1, h2, h3, -⟩ := b2_bases p
  refine ⟨fun h => ?_, fun h1' h3' hps => ?_⟩
  · simp [Mm.time, Mm.endOff, h, Mma.Site.pipe]
  · unfold Mm.time
    split
    · unfold Mm.pipeT; exact le_trans (by omega) (h2 _ _)
    · rename_i hpp
      split
      · exact le_trans (by omega) (h3 _ _)
      · cases hl : d.site.late
        · have hp0 := hps (by simpa using hpp) hl
          exact b2_pass p false _ (by unfold Mm.scans; rw [hp0]; omega)
        · have := passTime_ge (endBase p) (Mm.scans d n) (Mm.coll d.site)
          have := (b2_bases p).2.2.2
          show scanBase + 4 ≤ passTime (endBase p) _ _
          omega

/-- A role state has the startup's three shuffles before it. -/
private theorem b2_shfl3 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) {i : Role} {d : (roleCtl p L g i).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    3 ≤ cnt X g k Execution.isShfl := by
  obtain ⟨k0, hk0, s, e, h1, h2, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  have h := (TraceScan.entry_counts hp hX hg h1 h2 h3).1
  have hm := countP_mono (X := X) (g := g) Execution.isShfl (show k0 + 1 ≤ k by omega)
  simp only [TraceScan.shc] at h
  simp only [cnt]; omega

/-- **The barrier-2 table of a state of warps 0 to 12**: with no barrier-2 event before it, the
state is at most at the first barrier-2 site (`scanBase + 3`), below it unless its event is a
barrier-2 event, and at it if it is; after a barrier-2 event, it is later. -/
private theorem b2_table (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} {σ : (ctl p L g).D} (hg : g < L.threads)
    (hw : warp L g < 13) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (((X.tr g).take k).countP (Execution.isBarId 2) = 0 →
      time p L g (σ, cnt X g k) ≤ scanBase + 3) ∧
    (((X.tr g).take k).countP (Execution.isBarId 2) = 0 → ∀ e, X.get (g, k) = some e →
      (Execution.isBarId 2 e = false → time p L g (σ, cnt X g k) ≤ scanBase + 2) ∧
      (Execution.isBarId 2 e = true → scanBase + 3 ≤ time p L g (σ, cnt X g k))) ∧
    (1 ≤ ((X.tr g).take k).countP (Execution.isBarId 2) →
      scanBase + 4 ≤ time p L g (σ, cnt X g k)) := by
  have hno : ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f :=
    fun _ _ _ he => noUb_get hub he
  rcases σ with s | ⟨i, d⟩
  · have hc0 : ((X.tr g).take k).countP (Execution.isBarId 2) = 0 :=
      countP_zero _ fun j hj e he =>
        (TraceMma.start_quiet hp hX hg (inl_le (R := roleCtl p L) hσ hj.le) he).1
    have ht := startTime_le hσ
    simp only [time, scanBase]
    refine ⟨fun _ => by omega, fun _ e he => ⟨fun _ => by omega, fun hb => ?_⟩,
      fun h => by omega⟩
    rw [(TraceMma.start_quiet hp hX hg ⟨s, hσ⟩ he).1] at hb
    cases hb
  have hi := no_stub hp hX hg hσ
  have hsh := b2_shfl3 hp hX hg hσ
  by_cases h8 : warp L g < 8
  · have hi' : i = .softmax := by rw [hi]; simp [Role.ofWarp, h8]
    subst hi'
    have hL := TraceSoft.ledger hp hX hg h8 hk hσ hno
    have hT : (TraceSoft.ctOf L X g k).T2 = ((X.tr g).take k).countP (Execution.isBarId 2) :=
      rfl
    obtain ⟨t1, t2, t3⟩ := b2_smTime (p := p) (L := L) (g := g) d (cnt X g k)
    show (_ = 0 → Sm.time p L g d _ ≤ _) ∧ (_ = 0 → ∀ e, _ → (_ → Sm.time p L g d _ ≤ _) ∧
      (_ → _ ≤ Sm.time p L g d _)) ∧ (_ → _ ≤ Sm.time p L g d _)
    have hz : d.site = .setmax ∨ d.site = .bar1 →
        ((X.tr g).take k).countP (Execution.isBarId 2) = 0 := by
      rintro (h | h) <;> rw [← hT] <;> simp only [TraceSoft.Led, TraceSoft.Zero, h] at hL <;>
        exact hL.2.2.2.2.2.2.2.1
    refine ⟨fun h0 => ?_, fun h0 e he => ?_, fun h1 => ?_⟩
    · rcases b2_softLed hL (hT ▸ h0) with h | h
      · rw [t1 h]; omega
      · rw [t2 h]
    · have hev := (TraceSoft.ev_at hp hX hg he (noUb_get hub he) hσ).1
      rcases b2_softLed hL (hT ▸ h0) with h | h
      · rw [t1 h]
        refine ⟨fun _ => by omega, fun hb => ?_⟩
        obtain ⟨pc, kd⟩ := e
        simp only [Softmax.Control.Ev, h] at hev
        obtain ⟨_, _, _, rfl⟩ := hev
        cases hb
      · rw [t2 h]
        refine ⟨fun hb => ?_, fun _ => le_rfl⟩
        obtain ⟨pc, kd⟩ := e
        simp only [Softmax.Control.Ev, h] at hev
        subst hev
        cases hb
    · exact t3 (fun h => by have := hz (.inl h); omega)
        (fun h => by have := hz (.inr h); omega) hsh
  by_cases h12 : warp L g < 12
  · have hi' : i = .correction := by
      rw [hi]; simp [Role.ofWarp, h8, h12]
    subst hi'
    have hcw : Iface.IsCorr L g := by
      unfold Iface.IsCorr Iface.warp; unfold warp at h8 h12; omega
    obtain ⟨-, r, hr⟩ := TraceCorr.ledgerU hp hX hg hcw k d hk hσ hno
    have hT : ((X.tr g).take k).countP (Execution.isBarId 2) = TraceCorr.cnt d.site r .b2 :=
      hr .b2
    obtain ⟨t1, t2, t3⟩ := b2_crTime (p := p) (L := L) (g := g) d (cnt X g k)
    show (_ = 0 → Cr.time p L g d _ ≤ _) ∧ (_ = 0 → ∀ e, _ → (_ → Cr.time p L g d _ ≤ _) ∧
      (_ → _ ≤ Cr.time p L g d _)) ∧ (_ → _ ≤ Cr.time p L g d _)
    have hz : d.site = .setmax ∨ d.site = .bar1 →
        ((X.tr g).take k).countP (Execution.isBarId 2) = 0 := by
      rintro (h | h) <;> rw [hT, h] <;> rfl
    refine ⟨fun h0 => ?_, fun h0 e he => ?_, fun h1 => ?_⟩
    · rcases b2_corrCnt (hT ▸ h0) with h | h
      · rw [t1 h]; omega
      · rw [t2 h]
    · have hu := noUb_get hub he
      obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hu hσ
      have hev := Correction.Control.shape hp hat hinv hc hf hu
      rcases b2_corrCnt (hT ▸ h0) with h | h
      · rw [t1 h]
        refine ⟨fun _ => by omega, fun hb => ?_⟩
        obtain ⟨pc, kd⟩ := e
        simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
          h] at hev
        obtain ⟨_, _, _, rfl⟩ := hev
        cases hb
      · rw [t2 h]
        refine ⟨fun hb => ?_, fun _ => le_rfl⟩
        obtain ⟨pc, kd⟩ := e
        simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
          h] at hev
        subst hev
        cases hb
    · exact t3 (fun h => by have := hz (.inl h); omega)
        (fun h => by have := hz (.inr h); omega) hsh
  have hi' : i = .mma := by
    rw [hi]; simp [Role.ofWarp, show warp L g = 12 by omega]
  subst hi'
  have hH := TraceMma.hist hp hX hg k d hk hσ hno
  rcases d with s | ⟨u, d⟩
  · obtain ⟨hb0, -⟩ := hH
    have hb0' : ((X.tr g).take k).countP (Execution.isBarId 2) = 0 := hb0
    have ht : time p L g (.inr ⟨.mma, .inl s⟩, cnt X g k) ≤ scanBase + 2 := by
      show Mm.startT s ≤ _
      cases s <;> (simp only [Mm.startT, scanBase]; try omega)
    refine ⟨fun _ => by omega, fun _ e he => ⟨fun _ => ht, fun hb => ?_⟩, fun h => by omega⟩
    have hu := noUb_get hub he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hu hσ
    rcases TraceMma.start_event hp hat hc hf hinv.2 with ⟨-, _, rfl⟩ | ⟨-, rfl⟩ | ⟨-, _, rfl⟩ <;>
      cases hb
  · obtain ⟨hbN, -⟩ := hH
    have hbN' : ((X.tr g).take k).countP (Execution.isBarId 2) = TraceMma.barN d.site := hbN
    obtain ⟨t1, t2⟩ := b2_mmTime (p := p) d (cnt X g k)
    show (_ = 0 → Mm.time p d _ ≤ _) ∧ (_ = 0 → ∀ e, _ → (_ → Mm.time p d _ ≤ _) ∧
      (_ → _ ≤ Mm.time p d _)) ∧ (_ → _ ≤ Mm.time p d _)
    have hbar : TraceMma.barN d.site = 0 → d.site = .bar1 := by
      cases hs : d.site <;> simp [TraceMma.barN]
    refine ⟨fun h0 => by rw [t1 (hbar (hbN' ▸ h0))], fun h0 e he => ?_, fun h1 => ?_⟩
    · have hs := hbar (hbN' ▸ h0)
      have hu := noUb_get hub he
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hu hσ
      have hev := TraceMma.ev_bar (Mma.shape hp hat hc hf) hu
      rw [hs] at hev
      rw [t1 hs]
      refine ⟨fun hb => ?_, fun _ => le_rfl⟩
      rw [hb] at hev; cases hev
    · have hs : d.site ≠ .bar1 := fun h => by
        have h2 := hbN'; rw [h] at h2; simp only [TraceMma.barN] at h2; omega
      refine t2 hs hsh fun hp1 hl1 => ?_
      obtain ⟨r, w, hq, -⟩ := TraceMma.ledger hp hX hg hk hσ hno
      have ho := b2_ord hp1 hl1
      have hr := hq.pre (by omega)
      rw [hq.ps, ho, hr]
      rfl

/-- **The late case of barrier 2's lag**: a waiter that made a barrier-2 event before its
blocked one (the MMA warp's second `bar.sync 2`, after the pipeline or the CTA's empty first
pass). Needs the CTA's tile agreement across the roles (the `late` flag of the end sites). -/
@[expose] def Bar2Late (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g pc} {cnt : Option Nat}, ¬ HasUb X → g < L.threads → Frame.Pending L X g →
    ¬ Step.Released L X g → 0 < (X.tr g).length →
    X.IsBarrier (g, (X.tr g).length - 1) Iface.barTmem cnt pc →
    1 ≤ ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barTmem) →
    ∀ y, y < L.block → y / 32 ∈ Iface.barGroup Iface.barTmem →
    (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId Iface.barTmem) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barTmem) →
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g

/-- **Barrier 2's lag**: at its first `bar.sync 2` a waiter is past the site (`scanBase + 3`)
and a participant without a barrier-2 event is at most at it and has not exited
(`SchedFacts.bar_exit`); the late case is `Bar2Late`. -/
theorem barLagTmem (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) (hlate : Bar2Late p L X) :
    BarIdLag p L X Iface.barTmem := by
  intro g pc cnt hub hg hpd hnr hlen hlast y hy hyG hc
  rcases Nat.eq_zero_or_pos
    (((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barTmem)) with h0 | h1
  swap
  · exact hlate hub hg hpd hnr hlen hlast h1 y hy hyG hc
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨-, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  set Y := g / L.block * L.block + y with hYdef
  have hy13 : y / 32 < 13 := by
    simpa [Iface.barGroup, Iface.barTmem, Iface.barStart] using hyG
  have hwY : warp L Y < 13 := by unfold warp; rw [hmod]; exact hy13
  have hcY : (X.tr Y).countP (Execution.isBarId 2) = 0 := by
    have : (X.tr Y).countP (Execution.isBarId Iface.barTmem) = 0 := by omega
    exact this
  refine ⟨fun k pc' hk => ?_, ?_⟩
  · have h2 := hf.sched.bar_exit hY hwY hk
    have hle : Iface.bars X Y k Iface.barTmem ≤ (X.tr Y).countP (Execution.isBarId 2) :=
      (List.take_sublist _ _).countP_le
    omega
  -- the participant is at most at the first barrier-2 site
  have hYt : threadTime (timed p L) X Y ≤ scanBase + 3 := by
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      refine (b2_table hp hX hub hY hwY le_rfl hσ).1 ?_
      rw [List.take_length]; exact hcY
    · have hl0 : 0 < (X.tr Y).length := by
        rcases Nat.eq_zero_or_pos (X.tr Y).length with h | h
        · rw [h] at hσ hnone; rw [hσ] at hnone; cases hnone
        · exact h
      obtain ⟨e, he⟩ := get_of_lt (X := X) (g := Y) (show (X.tr Y).length - 1 < _ by omega)
      have hmem : e ∈ X.tr Y := List.mem_of_getElem? he
      have hbe : Execution.isBarId 2 e = false := by
        have := List.countP_eq_zero.mp hcY e hmem
        simpa using this
      have hc0 : ((X.tr Y).take ((X.tr Y).length - 1)).countP (Execution.isBarId 2) = 0 := by
        have : ((X.tr Y).take ((X.tr Y).length - 1)).countP (Execution.isBarId 2) ≤
            (X.tr Y).countP (Execution.isBarId 2) := (List.take_sublist _ _).countP_le
        omega
      have := ((b2_table hp hX hub hY hwY (Nat.sub_le _ _) hσ).2.1 hc0 e he).1 hbe
      omega
    · omega
  -- the waiter is past it
  have hK := hlast
  unfold Execution.IsBarrier at hK
  obtain ⟨σK, hσK⟩ := followed hp hX ht hK (fun f h => by cases h)
  have hwg : warp L g < 13 := hf.sched.bar_warp hg hK
  have hTK := b2_table hp hX hub hg hwg (Nat.sub_le _ _) hσK
  have hK3 := (hTK.2.1 h0 _ hK).2 rfl
  have hgt : scanBase + 4 ≤ threadTime (timed p L) X g := by
    rcases hσ' : Frame.stateAt (ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']; omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      refine (b2_table hp hX hub hg hwg le_rfl hσ').2.2 ?_
      have hs := countP_succ (X := X) hK (Execution.isBarId 2)
      rw [Nat.sub_add_cancel hlen] at hs
      rw [hs]; simp [Execution.isBarId, Iface.barTmem]
  omega

/-! ## The assembly -/

/-- The barriers some warp takes part in: 0, 2, 3 to 10, 11 and 12. -/
theorem barGroup_ne {id : Nat} (h : (Iface.barGroup id).Nonempty) :
    id = Iface.barStart ∨ id = Iface.barTmem ∨ (3 ≤ id ∧ id < 11) ∨ id = Iface.barSoft 0 ∨
      id = Iface.barSoft 1 := by
  unfold Iface.barGroup at h
  split_ifs at h with h0 h2 h11 h12 hs
  · exact .inl h0
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inr (.inl h11)))
  · exact .inr (.inr (.inr (.inr h12)))
  · exact .inr (.inr (.inl hs))
  · simp at h

/-- **`BarLag` from the lag of each barrier other than barrier 0**: barrier 2, the statistics
barriers and the softmax stage barriers. -/
theorem barLag_of_ids (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X)
    (h2 : BarIdLag p L X Iface.barTmem)
    (hstat : ∀ id, 3 ≤ id → id < 11 → BarIdLag p L X id)
    (hsoft : ∀ st < 2, BarIdLag p L X (Iface.barSoft st)) :
    Iface.BarLag L (timed p L) X where
  lag := fun {g id pc cnt} hub hg hpd hnr hlen hlast y hy hyG hc => by
    have hne : (Iface.barGroup id).Nonempty :=
      ⟨_, hf.sched.bar_group (g := g) (k := (X.tr g).length - 1) hg hlast⟩
    rcases barGroup_ne hne with rfl | rfl | ⟨h3, h11⟩ | rfl | rfl
    · exact barLag0 hp hX ht hf hub hg hpd hnr hlen hlast y hy hyG hc
    · exact h2 hub hg hpd hnr hlen hlast y hy hyG hc
    · exact hstat id h3 h11 hub hg hpd hnr hlen hlast y hy hyG hc
    · exact hsoft 0 (by omega) hub hg hpd hnr hlen hlast y hy hyG hc
    · exact hsoft 1 (by omega) hub hg hpd hnr hlen hlast y hy hyG hc

/-- **The lag of the CTA barriers**: barrier 0 and barrier 2's first arrival are proved; the
remaining premises are barrier 2's late case (`Bar2Late`), the statistics barriers and the
softmax stage barriers. -/
theorem barLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) (hlate : Bar2Late p L X)
    (hstat : ∀ id, 3 ≤ id → id < 11 → BarIdLag p L X id)
    (hsoft : ∀ st < 2, BarIdLag p L X (Iface.barSoft st)) :
    Iface.BarLag L (timed p L) X :=
  barLag_of_ids hp hX ht hf (barLagTmem hp hX ht hf hlate) hstat hsoft

end
end PTX.Kernels.TmlFa4Fwd.Proof.Time
