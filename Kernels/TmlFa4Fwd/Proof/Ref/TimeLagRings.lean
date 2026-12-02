-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TimeLag
public import Kernels.TmlFa4Fwd.Proof.Ref.TimeBar
public import Kernels.TmlFa4Fwd.Proof.Ref.NextLag
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar

public section

/-! # The lags of the output objects (`Ref/TimeLagRings.lean`)

`Iface.MbarLag` under `Time.timed p L` for the objects of the output hand-offs:

* `ready st` (`lag_ready`): the correction lanes arrive in their final stage (a pipeline slot,
  before the tail); the output lane polls once, at the tail (`tailBase p + 2 + 8 st`);
* `free st` (`lag_free`): the output lanes arrive in the tail; the correction lanes' polls in
  their final stage pass on the fresh object, and stage 1's poll at the end of a tile
  (`doneBase p + 2`) needs the arrival.

Both bounds are `stepT B` (2 for no production, `B` for one) and the total is the CTA's tile
flag; executions with undefined behaviour take a zero total (`lagR_split`). The premise
`OutPhases` is WP1's pass agreement (the tile flag of the CTA at the tail, the second pass and
the end) and the first pass's time bound (`cmax`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Generic helpers -/

/-- **A lag contract from one for executions without undefined behaviour**: with undefined
behaviour the waits and bounds are vacuous and a zero total makes the rest trivial. -/
theorem lagR_split {b : Iface.Mb}
    (h : ¬ HasUb X → ∃ τ total, Iface.MbarLag L (timed p L) X b τ total) :
    ∃ τ total, Iface.MbarLag L (timed p L) X b τ total := by
  by_cases hub : HasUb X
  · exact ⟨fun _ _ => 2, fun _ => 0,
      { mono := fun _ => monotone_const
        two := fun _ => le_rfl
        wait := fun h => (h hub).elim
        early := fun _ _ hk hkt _ => by omega
        exit := fun _ _ _ => Nat.zero_le _
        bound := fun h => (h hub).elim }⟩
  · exact h hub

/-- The bounds `2` for no production and `B` for any. -/
@[expose] def stepT (B : Nat) (_c k : Nat) : Nat := if k = 0 then 2 else B

theorem stepT_mono {B : Nat} (hB : 2 ≤ B) (c : Nat) : Monotone (stepT B c) := by
  intro a b h
  unfold stepT
  split_ifs <;> omega

theorem lagR_noUb (hub : ¬ HasUb X) {y k : Nat} : TraceEpi.NoUb X y k :=
  fun _ _ _ he => noUb_get hub he

/-- **The site of a pending poller**: its followed end state is a state of its warp's role
whose site fires a wait on the polled object. -/
theorem lagR_pollRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    {ml : Loc} {δ : Nat} (hpoll : PollsOn kernel Assumptions.all L X g ml δ) :
    ∃ (i : Role) (d : (roleCtl p L g i).D), σ = .inr ⟨i, d⟩ ∧ i = Role.ofWarp (warp L g) ∧
      ∃ t ins e o, (roleCtl p L g i).AtD d t ∧ (roleCtl p L g i).inv d ∧
        kernel.code[(roleCtl p L g i).pc d]? = some ins ∧
        Fires ((roleCtl p L g i).pc d) (eventTmpl Assumptions.all L g t ins.op) e o ∧
        ∃ par ok sc, e = ⟨e.pc, .wait ml par ok true sc⟩ := by
  obtain ⟨t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rcases σ with s | ⟨i, d⟩
  · exfalso
    have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨pce, kd⟩ := e
    simp only [Event.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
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
  · exact ⟨i, d, rfl, no_stub hp hX hpd.1 hσ, t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩

theorem lagR_role_epi {g : Nat} (h : Iface.IsEpi L g) : Role.ofWarp (warp L g) = .epilogue := by
  unfold Iface.IsEpi Iface.warp at h
  unfold Role.ofWarp warp
  simp [h]

theorem lagR_role_corr {g : Nat} (h : Iface.IsCorr L g) :
    Role.ofWarp (warp L g) = .correction := by
  unfold Iface.IsCorr Iface.warp at h
  unfold Role.ofWarp warp
  split_ifs <;> first | rfl | omega

/-- A thread's whole count is at least its prefix's. -/
theorem lagR_take_le {y j : Nat} (f : Event → Bool) :
    ((X.tr y).take j).countP f ≤ (X.tr y).countP f := by
  have := take_countP_mono (X := X) (y := y) f (show min j (X.tr y).length ≤ (X.tr y).length
    from Nat.min_le_right _ _)
  simpa [List.take_take, List.take_length] using
    (List.take_prefix j (X.tr y)).sublist.countP_le (p := f)


/-! ## Productions of a plain arriver -/

theorem lagR_commits0 (hf : Iface.ThreadFacts L X) {y k : Nat} (hy : y < L.threads)
    {b : Iface.Mb} (hb : ¬ b.Committer L y) : Iface.commits L X y k b = 0 := by
  unfold Iface.commits Iface.pre
  rw [List.countP_eq_zero]
  intro e he hc
  obtain ⟨j, hj⟩ := Protocol.at_of_mem (List.mem_of_mem_take he)
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | tc k =>
    cases k with
    | commit sp =>
      have hm : sp.mbar = b.loc L (Iface.cta L y) := by simpa [Domain.commitsTo] using hc
      obtain ⟨b', hb', hC, -⟩ := hf.ring.commit hy hj rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Protocol.Mb.loc_inj hb'
      exact hb hC
    | _ => simp [Domain.commitsTo] at hc
  | _ => simp [Domain.commitsTo] at hc

theorem lagR_arriveOns0 (hf : Iface.ThreadFacts L X) {y k : Nat} (hy : y < L.threads)
    {b : Iface.Mb} (hb : ¬ b.ArriverOn L y) : Iface.arriveOns L X y k b = 0 := by
  unfold Iface.arriveOns Iface.pre
  rw [List.countP_eq_zero]
  intro e he hc
  obtain ⟨j, hj⟩ := Protocol.at_of_mem (List.mem_of_mem_take he)
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | asyncArrive ml ni =>
    cases ni with
    | false => simp [MbarRing.arriveOnTo] at hc
    | true =>
      have hm : ml = b.loc L (Iface.cta L y) := by simpa [MbarRing.arriveOnTo] using hc
      obtain ⟨-, b', hb', hA⟩ := hf.ring.arriveOn hy hj rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Protocol.Mb.loc_inj hb'
      exact hb hA
  | _ => simp [MbarRing.arriveOnTo] at hc

/-- **The productions of a plain arriver** at a prefix are its arrivals. -/
theorem lagR_prodAt (hf : Iface.ThreadFacts L X) {y k : Nat} (hy : y < L.threads)
    {b : Iface.Mb} (h0 : b.copiesPerArrive = 0) (hC : ¬ b.Committer L y)
    (hA : ¬ b.ArriverOn L y) : prodAt L X y k b = Iface.arrs L X y k b := by
  unfold prodAt
  rw [lagR_commits0 hf hy hC, lagR_arriveOns0 hf hy hA]
  simp [h0]

/-- **What a plain arriver produced** is at least its arrivals before any event. -/
theorem lagR_produced_ge (hf : Iface.ThreadFacts L X) {y j : Nat} (hy : y < L.threads)
    {b : Iface.Mb} (h0 : b.copiesPerArrive = 0) (hC : ¬ b.Committer L y)
    (hA : ¬ b.ArriverOn L y) : Iface.arrs L X y j b ≤ b.produced L X y := by
  rw [← prodAt_length, lagR_prodAt hf hy h0 hC hA]
  unfold Iface.arrs Iface.pre arrivals
  simpa using lagR_take_le (X := X) (y := y) (j := j) (arrivesOn (b.loc L (Iface.cta L y)))

/-! ## The output warp's and the correction warps' sites -/

/-- The output warp's poll of a ready object is at the stage's ready site. -/
theorem lagR_epiPoll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (he : Iface.IsEpi L g)
    {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2} {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.ready st).loc L (Iface.cta L g))
      δ) :
    ∃ d : Epilogue.D, σ = .inr ⟨.epilogue, d⟩ ∧ d.site = .ready st := by
  obtain ⟨i, d, rfl, hi, t, ins, e, o, hat, -, hc, hf, par, ok, sc, hee⟩ :=
    lagR_pollRole hp hX hub hpd hσ hpoll
  rw [lagR_role_epi he] at hi
  subst hi
  have hE := TraceEpi.epiKind (Epilogue.shape hp hat hc hf)
  obtain ⟨pce, kd⟩ := e
  simp only [Event.mk.injEq] at hee
  obtain ⟨-, rfl⟩ := hee
  unfold TraceEpi.EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨st', ok', hs, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> try cases h
  simp only [Kind.wait.injEq] at h
  obtain ⟨hl, -⟩ := h
  have : Iface.Mb.ready st = .ready st' :=
    (Protocol.Mb.loc_inj (L := L) (c := Iface.cta L g) (c' := Iface.cta L g) hl).1
  cases this
  exact ⟨d, rfl, hs⟩

/-- An output lane's exit is at an exit site. -/
theorem lagR_epiExit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {y j pc : Nat} (hy : y < L.threads)
    (he : Iface.IsEpi L y) (hx : X.get (y, j) = some ⟨pc, .exit⟩) :
    ∃ d : Epilogue.D, ∃ l, Frame.stateAt (ctl p L) X y j = some (some (.inr ⟨.epilogue, d⟩)) ∧
      d.site = .exit l := by
  have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ⟩ := followed hp hX ht hx hnu
  rcases σ with s | ⟨i, d⟩
  · exact (start_not_exit (start_ev hp hX hx hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl).elim
  have hi := no_stub hp hX hy hσ
  rw [lagR_role_epi he] at hi
  subst hi
  have hE := TraceEpi.epiKind (TraceEpi.ev hp hX hx hnu hσ)
  unfold TraceEpi.EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨l, hs, -⟩ <;> try cases h
  exact ⟨d, l, hσ, hs⟩

/-- A correction lane's poll of a free object is at its final stage's second poll or, for
stage 1, at the end. -/
theorem lagR_corrPollFree (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (hw : Iface.IsCorr L g)
    {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2} {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.free st).loc L (Iface.cta L g))
      δ) :
    ∃ d : Correction.Control.D, σ = .inr ⟨.correction, d⟩ ∧
      (d.site = .fw st 1 ∨ ∃ l, st = 1 ∧ d.site = .wend l) := by
  obtain ⟨i, d, rfl, hi, t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, hee⟩ :=
    lagR_pollRole hp hX hub hpd hσ hpoll
  rw [lagR_role_corr hw] at hi
  subst hi
  obtain ⟨pce, kd⟩ := e
  simp only [Event.mk.injEq] at hee
  obtain ⟨-, rfl⟩ := hee
  have hE := Correction.Control.shape hp hat hinv hc hf (fun f h => by cases h)
  obtain ⟨-, -, hl, -, hs⟩ := TraceCorr.wait_site hE
  refine ⟨d, rfl, ?_⟩
  rcases hs with ⟨s, kk, hs⟩ | ⟨l, hs⟩
  · rw [hs] at hl ⊢
    rcases TraceCorr.fin2 s with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp only [Correction.pollOff] at hl
    all_goals
      have ho := TraceCorr.bl_eq hl.symm
      simp only [Iface.Mb.off] at ho
      first
      | (obtain rfl : st = 0 := Fin.ext (by omega); exact .inl rfl)
      | (obtain rfl : st = 1 := Fin.ext (by omega); exact .inl rfl)
      | omega
  · rw [hs] at hl ⊢
    simp only [Correction.pollOff] at hl
    have ho := TraceCorr.bl_eq hl.symm
    simp only [Iface.Mb.off] at ho
    obtain rfl : st = 1 := Fin.ext (by omega)
    exact .inr ⟨l, rfl, rfl⟩

/-- A correction lane's exit is at an exit site. -/
theorem lagR_corrExit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {y j pc : Nat} (hy : y < L.threads)
    (hw : Iface.IsCorr L y) (hx : X.get (y, j) = some ⟨pc, .exit⟩) :
    ∃ d : Correction.Control.D, ∃ l,
      Frame.stateAt (ctl p L) X y j = some (some (.inr ⟨.correction, d⟩)) ∧ d.site = .exit l := by
  have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ⟩ := followed hp hX ht hx hnu
  rcases σ with s | ⟨i, d⟩
  · exact (start_not_exit (start_ev hp hX hx hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl).elim
  have hi := no_stub hp hX hy hσ
  rw [lagR_role_corr hw] at hi
  subst hi
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX hx hnu hσ
  obtain ⟨l, hs⟩ := TraceCorr.exit_site (Correction.Control.shape hp hat hinv hc hf hnu)
  exact ⟨d, l, hσ, hs⟩

/-! ## Times of the output warp's and the correction warps' sites -/

theorem lagR_epiTime_ready {g : Nat} {d : Epilogue.D} {st : Fin 2} (hs : d.site = .ready st)
    (n : Ghost) : time p L g (.inr ⟨.epilogue, d⟩, n) = tailBase p + (2 + 8 * st.val) := by
  simp [time, roleTime, Out.time, hs, Out.tail, Out.tailOff]

theorem lagR_corrTime_wend {g : Nat} {d : Correction.Control.D} (hs : d.site = .wend true)
    (n : Ghost) : time p L g (.inr ⟨.correction, d⟩, n) = doneBase p + 2 := by
  simp [time, roleTime, Cr.time, hs, Cr.part, Cr.endOff, endT]

theorem lagR_tail_lt_end (p : Params) : tailBase p + 32 < endBase p := by
  unfold endBase span; omega

theorem lagR_prime_lt_tail (p : Params) : primeBase p + 1024 ≤ tailBase p := by
  unfold tailBase clk pipeBase; omega

theorem lagR_end_le_done (p : Params) : endBase p ≤ doneBase p := by
  unfold doneBase; omega

theorem lagR_two_le_tail (p : Params) : 2 ≤ tailBase p := by
  have := lagR_prime_lt_tail p; unfold primeBase scanBase at this; omega

/-- A correction site of the second pass or the end after it has made both ready arrivals. -/
theorem lagR_corr_late_rd {s : Correction.Site} (h : Cr.late s = true) (r : Nat) (st : Fin 2) :
    TraceCorr.cnt s r (.rd st) = 1 := by
  rcases TraceCorr.fin2 st with rfl | rfl <;>
  cases s <;> simp only [Cr.late, Bool.false_eq_true] at h <;>
    first
    | (rename_i k _; cases k <;>
        simp_all [TraceCorr.cnt, Correction.scanLate, Epilogue.Scan.late, TraceCorr.final1,
          TraceCorr.vec])
    | (rename_i k; cases k <;>
        simp_all [TraceCorr.cnt, Correction.scanLate, Epilogue.Scan.late, TraceCorr.final1,
          TraceCorr.vec])

theorem lagR_corr_off (s : Correction.Site) : (Cr.tailOff s).getD (Cr.roundOff s) ≤ 252 := by
  cases s <;> simp only [Cr.tailOff, Cr.roundOff, Option.getD_some, Option.getD_none] <;> omega

theorem lagR_endOff_late {s : Correction.Site} {l : Bool} {o : Nat}
    (h : Cr.endOff s = some (l, o)) : Cr.late s = l ∧ o ≤ 6 := by
  cases s <;> simp only [Cr.endOff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [Cr.late]

theorem lagR_epi_late_pos {s : Epilogue.Site} (h : Out.late s = true) : TraceEpi.pos s = 10 := by
  cases s <;> simp only [Out.late, Bool.false_eq_true] at h <;>
    simp [TraceEpi.pos, h]

theorem lagR_epi_tailOff (s : Epilogue.Site) : Out.tailOff s ≤ 17 := by
  cases s <;> simp only [Out.tailOff] <;> omega

/-! ## The premise: the CTA's tile and the first pass's times -/

/-- **The output phases** of an execution: the CTA's tile flag `tile c` (WP1's pass agreement,
`TraceScan.Picked`: whether the first pass of CTA `c` picked a tile) agrees with the output and
correction lanes' sites (the tail and the second pass only with a tile; the end's flag is the
tile's), and the first pass's states are before the prime region (the first scan makes at most
`cmax p` collectives, `TraceScan.reached_le`). Both follow from WP1's reference values
(`TraceScan.Fits`, `TraceScanCorr.CFits`) at every state. -/
structure OutPhases (p : Params) (L : Launch) (X : Execution) (tile : Nat → Bool) : Prop where
  epi_tail : ∀ {g k : Nat} {d : Epilogue.D}, g < L.threads → k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) →
    Out.tail d.site = true → tile (Iface.cta L g) = true
  epi_exit : ∀ {g k : Nat} {d : Epilogue.D} {l : Bool}, g < L.threads → k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) →
    d.site = .exit l → l = tile (Iface.cta L g)
  corr_end : ∀ {g k : Nat} {d : Correction.Control.D} {l : Bool}, g < L.threads →
    k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
    (d.site = .wend l ∨ d.site = .exit l) → l = tile (Iface.cta L g)
  epi_first : ∀ {g k : Nat} {d : Epilogue.D}, g < L.threads → k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) →
    d.site ≠ .start → Out.tail d.site = false → Out.late d.site = false →
    Out.time p d (cnt X g k) < primeBase p
  corr_first : ∀ {g k : Nat} {d : Correction.Control.D}, g < L.threads →
    k ≤ (X.tr g).length →
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
    d.site ≠ .setmax → d.site ≠ .bar1 → Cr.part d.site = none → Cr.endOff d.site = none →
    Cr.late d.site = false → Cr.time p L g d (cnt X g k) < primeBase p

/-- A correction state without its ready arrival of stage `st` is before the tail. -/
theorem lagR_corrEarly {tile : Nat → Bool} (hO : OutPhases p L X tile) {g k r : Nat}
    {d : Correction.Control.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩))) {st : Fin 2}
    (hrd : TraceCorr.cnt d.site r (.rd st) = 0) :
    time p L g (.inr ⟨.correction, d⟩, cnt X g k) + 1 < tailBase p := by
  have hlate : Cr.late d.site = false := by
    cases h : Cr.late d.site
    · rfl
    · rw [lagR_corr_late_rd h r st] at hrd; cases hrd
  have hpt := lagR_prime_lt_tail p
  show Cr.time p L g d (cnt X g k) + 1 < tailBase p
  have hfirst := hO.corr_first hg hk hσ
  unfold Cr.time
  split
  · rename_i stp past _
    have ho := lagR_corr_off d.site
    have hb : bandC stp.val + (Cr.tailOff d.site).getD (Cr.roundOff d.site) + 1 < span := by
      have := stp.isLt; unfold span bandC; omega
    have := clk_lt_tail (p := p) (a := cnt X g k (Correction.cls L g (.nb stp)) -
      if past = true then 1 else 0) hb
    unfold clk at this ⊢; omega
  · rename_i hpart
    split
    · rename_i l o heo
      obtain ⟨hl, ho⟩ := lagR_endOff_late heo
      rw [hlate] at hl
      subst hl
      unfold endT; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rename_i hend
      have hsb : scanBase + 4 < tailBase p := by
        have := lagR_prime_lt_tail p; have := scanBase_le_primeBase p; omega
      by_cases h1 : d.site = .setmax
      · simp only [h1, ↓reduceIte]; omega
      by_cases h2 : d.site = .bar1
      · simp only [h2, ↓reduceIte, reduceCtorEq]; omega
      have := hfirst h1 h2 hpart hend hlate
      unfold Cr.time at this
      rw [hpart, hend] at this
      simp only [h1, h2, ↓reduceIte] at this ⊢
      omega

/-- An output state without its free arrival of stage `st` is before the second pass. -/
theorem lagR_epiEarly {tile : Nat → Bool} (hO : OutPhases p L X tile) {g k : Nat}
    {d : Epilogue.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩))) {st : Fin 2}
    (hfr : TraceEpi.arrF d.site (.free st) = 0) :
    time p L g (.inr ⟨.epilogue, d⟩, cnt X g k) + 1 < endBase p := by
  have hte := lagR_tail_lt_end p
  have hpt := lagR_prime_lt_tail p
  show Out.time p d (cnt X g k) + 1 < endBase p
  by_cases h0 : d.site = .start
  · simp only [Out.time, h0, ↓reduceIte]
    have := scanBase_le_primeBase p; omega
  by_cases ht : Out.tail d.site = true
  · simp only [Out.time, h0, ht, ↓reduceIte]
    have := lagR_epi_tailOff d.site; omega
  have hl : Out.late d.site = false := by
    cases h : Out.late d.site
    · rfl
    · have hp10 := lagR_epi_late_pos h
      simp only [TraceEpi.arrF, hp10] at hfr
      have := st.isLt
      split_ifs at hfr; omega
  have := hO.epi_first hg hk hσ h0 (by simpa using ht) hl
  omega

/-! ## The ready objects -/

/-- The output lane's ready poll needs the correction lanes' arrival. -/
theorem lagR_readyNeed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) {d : Epilogue.D} {st : Fin 2}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (.inr ⟨.epilogue, d⟩)))
    (hs : d.site = .ready st) :
    (Iface.Mb.ready st).need (Iface.polls L X g (X.tr g).length (.ready st)) = 1 := by
  have hl := (TraceEpi.ledger hp hX hg le_rfl hσ (lagR_noUb hub)).1 (.ready st)
  simp only at hl
  have : Iface.polls L X g (X.tr g).length (.ready st) = 0 := by
    show okPolls _ ((X.tr g).take _) = 0
    unfold okPolls
    rw [hl, hs]
    rcases TraceCorr.fin2 st with rfl | rfl <;> rfl
  rw [this]; rfl

/-- **The lag of ready object `st`**: the output lane polls it once, at the tail, after the
correction lanes' arrival in their final stage (in the pipeline, before the tail); a CTA
without a tile has no arrival and no poll. -/
theorem lag_ready (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X)
    (hO : ¬ HasUb X → ∃ tile, OutPhases p L X tile) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.ready st) τ total := by
  refine lagR_split fun hub => ?_
  obtain ⟨tile, hO⟩ := hO hub
  have hT2 := lagR_two_le_tail p
  have hpt := lagR_prime_lt_tail p
  refine ⟨stepT (tailBase p), fun c => if tile c then 1 else 0,
    mbarLag_of hp hX ht (stepT_mono hT2) (fun _ => by simp [stepT]) ?_ ?_ ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨d, rfl, hs⟩ := lagR_epiPoll hp hX hub' hpd hb hσ hpoll
    rw [lagR_readyNeed hp hX hub' hg hσ hs, lagR_epiTime_ready hs]
    simp [stepT]
  · -- early
    intro y k σ hy hmk hne hk hσ hlt
    have hw : Iface.IsCorr L y := by
      rcases hmk.1 with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim
    rw [lagR_prodAt hf hy rfl id id] at hlt ⊢
    have h0 : Iface.arrs L X y k (.ready st) = 0 := by split_ifs at hlt <;> omega
    rw [h0]
    simp only [stepT, Nat.zero_add, one_ne_zero, ↓reduceIte]
    rcases σ with s | ⟨i, d⟩
    · have := startTime_le hσ
      simp only [time]
      have := scanBase_le_primeBase p
      unfold scanBase at this; omega
    · have hi := no_stub hp hX hy hσ
      rw [lagR_role_corr hw] at hi
      subst hi
      obtain ⟨-, r, hc⟩ := TraceCorr.ledgerU hp hX hy hw k d hk hσ (lagR_noUb hub)
      have hrd := hc (.rd st)
      rw [← TraceCorr.cnt_arrs (.ready st) (.rd st) rfl, h0] at hrd
      exact lagR_corrEarly hO hy hk hσ hrd.symm
  · -- exit
    intro y j pc hy hmk hx
    have hw : Iface.IsCorr L y := by
      rcases hmk.1 with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim
    obtain ⟨d, l, hσ, hs⟩ := lagR_corrExit hp hX ht hy hw hx
    have hj : j ≤ (X.tr y).length := (Protocol.lt_len_of_at hx).le
    obtain ⟨-, r, hc⟩ := TraceCorr.ledgerU hp hX hy hw j d hj hσ (lagR_noUb hub)
    have hl := hO.corr_end hy hj hσ (.inr hs)
    have hrd := hc (.rd st)
    rw [← TraceCorr.cnt_arrs (.ready st) (.rd st) rfl, hs] at hrd
    have hge := lagR_produced_ge hf hy (b := .ready st) (j := j) rfl id id
    rw [hrd] at hge
    refine le_trans ?_ hge
    rw [← hl]
    rcases TraceCorr.fin2 st with rfl | rfl <;> cases l <;>
      simp [TraceCorr.cnt, TraceCorr.vec]
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨d, rfl, hs⟩ := lagR_epiPoll hp hX hub' hpd hb hσ hpoll
    rw [lagR_readyNeed hp hX hub' hg hσ hs,
      hO.epi_tail hg le_rfl hσ (by rw [hs]; rfl)]
    simp

/-! ## The free objects -/

/-- A correction lane's free poll needs nothing, except stage 1's at the end of a tile. -/
theorem lagR_freeNeed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw : Iface.IsCorr L g)
    {d : Correction.Control.D} {st : Fin 2}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (.inr ⟨.correction, d⟩)))
    (hs : d.site = .fw st 1 ∨ ∃ l, st = 1 ∧ d.site = .wend l) :
    (Iface.Mb.free st).need (Iface.polls L X g (X.tr g).length (.free st)) =
      if d.site = .wend true then 1 else 0 := by
  obtain ⟨-, r, hc⟩ := TraceCorr.ledgerU hp hX hg hw _ d le_rfl hσ (lagR_noUb hub)
  rw [TraceCorr.cnt_polls (.free st) (.fr st) rfl, hc (.fr st)]
  rcases hs with hs | ⟨l, rfl, hs⟩
  · rw [hs]
    rcases TraceCorr.fin2 st with rfl | rfl <;>
      simp [TraceCorr.cnt, TraceCorr.vec, Iface.Mb.need, Iface.Mb.pollOffset]
  · rw [hs]
    cases l <;> simp [TraceCorr.cnt, TraceCorr.vec, TraceCorr.first1, TraceCorr.final1,
      Iface.Mb.need, Iface.Mb.pollOffset]

/-- **The lag of free object `st`**: the correction lanes' polls before their final stores pass
on the fresh object; stage 1's poll at the end of a tile needs the output lanes' arrival, made
in the tail, before the second pass. -/
theorem lag_free (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X)
    (hO : ¬ HasUb X → ∃ tile, OutPhases p L X tile) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.free st) τ total := by
  refine lagR_split fun hub => ?_
  obtain ⟨tile, hO⟩ := hO hub
  have hE2 : 2 ≤ endBase p := by
    have := lagR_two_le_tail p; have := lagR_tail_lt_end p; omega
  refine ⟨stepT (endBase p), fun c => if tile c then 1 else 0,
    mbarLag_of hp hX ht (stepT_mono hE2) (fun _ => by simp [stepT]) ?_ ?_ ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨d, rfl, hs⟩ := lagR_corrPollFree hp hX hub' hpd hb hσ hpoll
    rw [lagR_freeNeed hp hX hub' hg hb hσ hs]
    split_ifs with hw
    · rw [lagR_corrTime_wend hw]
      have := lagR_end_le_done p
      simp only [stepT, one_ne_zero, ↓reduceIte]; omega
    · simp only [stepT, ↓reduceIte]; exact time_ge_two _
  · -- early
    intro y k σ hy hmk hne hk hσ hlt
    have he : Iface.IsEpi L y := by
      rcases hmk.1 with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim
    rw [lagR_prodAt hf hy rfl id id] at hlt ⊢
    have h0 : Iface.arrs L X y k (.free st) = 0 := by split_ifs at hlt <;> omega
    rw [h0]
    simp only [stepT, Nat.zero_add, one_ne_zero, ↓reduceIte]
    rcases σ with s | ⟨i, d⟩
    · have := startTime_le hσ
      simp only [time]
      have := lagR_prime_lt_tail p
      have := lagR_tail_lt_end p
      have := scanBase_le_primeBase p
      unfold scanBase at this; omega
    · have hi := no_stub hp hX hy hσ
      rw [lagR_role_epi he] at hi
      subst hi
      have hl := (TraceEpi.ledger hp hX hy hk hσ (lagR_noUb hub)).2.1 (.free st)
      simp only at hl
      have hfr : TraceEpi.arrF d.site (.free st) = 0 := by
        rw [← hl]; exact h0
      exact lagR_epiEarly hO hy hk hσ hfr
  · -- exit
    intro y j pc hy hmk hx
    have he : Iface.IsEpi L y := by
      rcases hmk.1 with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim
    obtain ⟨d, l, hσ, hs⟩ := lagR_epiExit hp hX ht hy he hx
    have hj : j ≤ (X.tr y).length := (Protocol.lt_len_of_at hx).le
    have hl := (TraceEpi.ledger hp hX hy hj hσ (lagR_noUb hub)).2.1 (.free st)
    simp only at hl
    have hfl := hO.epi_exit hy hj hσ hs
    have hge := lagR_produced_ge hf hy (b := .free st) (j := j) rfl id id
    have harr : Iface.arrs L X y j (.free st) = TraceEpi.arrF d.site (.free st) := hl
    rw [harr, hs] at hge
    refine le_trans ?_ hge
    rw [← hfl]
    have := st.isLt
    cases l <;> simp only [TraceEpi.arrF, TraceEpi.pos, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> omega
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨d, rfl, hs⟩ := lagR_corrPollFree hp hX hub' hpd hb hσ hpoll
    rw [lagR_freeNeed hp hX hub' hg hb hσ hs]
    split_ifs with hw htl
    · rfl
    · exact absurd (hO.corr_end hg le_rfl hσ (.inl hw)).symm htl
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-! ## The progress contract from the remaining premises -/

/-- The objects whose lag is proved here or in `Ref/TimeOut.lean` (with their own premises):
`ready`, `free`, `kvFull`, and the unused objects. -/
@[expose] def lagDone : Iface.Mb → Bool
  | .ready _ | .free _ | .kvFull _ | .unused _ => true
  | _ => false

/-- **The open lag premises of one consistent execution**: the output pass agreement
(`OutPhases`), the loader's K/V premises (`LdKvPrem`), the lags of the objects not yet proved,
barrier 2's second arrival, the statistics and the softmax stage barriers. -/
structure LagRest (p : Params) (L : Launch) (X : Execution) : Prop where
  out : ¬ HasUb X → ∃ tile, OutPhases p L X tile
  kv : LdKvPrem p L X
  mbar : ∀ b : Iface.Mb, lagDone b = false → ∃ τ total, Iface.MbarLag L (timed p L) X b τ total
  bar2 : Bar2Late p L X
  stat : ∀ id, 3 ≤ id → id < 11 → BarIdLag p L X id
  soft : ∀ st < 2, BarIdLag p L X (Iface.barSoft st)

/-- **The open next-step premises of one maximal execution**: the recorded static parts of the
warps' collectives, the group lag of each role, and lane 0's lag at the allocation. -/
structure NextRest (p : Params) (L : Launch) (X : Execution) : Prop where
  wrec : WarpRec (ctl p L) X (NextLag.wkey L)
  soft : NextLag.GroupLag p L X (NextLag.RoleGrp L .softmax)
  corr : NextLag.GroupLag p L X (NextLag.RoleGrp L .correction)
  mma : NextLag.GroupLag p L X (NextLag.RoleGrp L .mma)
  epi : NextLag.GroupLag p L X (NextLag.RoleGrp L .epilogue)
  ld : ∀ b, NextLag.GroupLag p L X (NextLag.RoleGrp L (.loader b))
  pub : NextColl.PublishLag p L X

/-- **The lag premises** of a consistent execution from the open ones. -/
theorem lagPrem_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) (hR : LagRest p L X) :
    LagPrem p L X where
  mbar b _ := by
    cases hb : lagDone b
    · exact hR.mbar b hb
    · cases b with
      | ready st => exact lag_ready hp hX ht hf hR.out st
      | free st => exact lag_free hp hX ht hf hR.out st
      | kvFull j => exact lag_kvFull hp hX ht hR.kv j
      | unused k => exact ⟨_, _, unusedLag k⟩
      | _ => simp [lagDone] at hb
  bar := barLag hp hX ht hf hR.bar2 hR.stat hR.soft

/-- **The next-step inputs** of a maximal execution of a safe launch from the open ones. -/
theorem nextInputs_of (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Frame.Tracked (ctl p L) X)
    (hf : Iface.ThreadFacts L X) (ha : Iface.AsyncFacts L m X) (hR : NextRest p L X) :
    NextInputs p L m X :=
  have hW := NextLag.warpLag hp hmax (safe_noUb (hs.2 X hmax.1)) ht hf hR.wrec hR.soft hR.corr
    hR.mma hR.epi hR.ld
  { warp := hW
    coll := NextColl.collFacts hp hs hmax hf ha hW hR.pub
    issue := Next.issuePrem hp }

/-- **`Iface.Contract.progress`** for `TmlFa4Fwd`'s time table from the thread facts, the
asynchronous facts and the open premises `LagRest` (every consistent execution) and `NextRest`
(every maximal execution of a safe launch). -/
theorem progress_all' (hp : Pre p L m)
    (hf : ∀ X, Consistent L kernel Assumptions.all m X →
      Iface.ThreadFacts L X ∧ Frame.Tracked (ctl p L) X)
    (ha : ∀ X, Consistent L kernel Assumptions.all m X → Iface.AsyncFacts L m X)
    (hlag : ∀ X, Consistent L kernel Assumptions.all m X → LagRest p L X)
    (hnext : SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
      NextRest p L X) :
    ∃ M : Iface.Timed L, (∀ g < L.threads, (M.code g).Sound) ∧
      (∀ X, Consistent L kernel Assumptions.all m X → Iface.TimeFacts L M X) ∧
      (SafeGoal kernel Assumptions.all L m → ∀ X g, Maximal L kernel Assumptions.all m X →
        Frame.Pending L X g → Iface.ThreadNext L m M X g) :=
  progress_all hp (fun X hX => (hf X hX).2)
    (fun X hX => lagPrem_of hp hX (hf X hX).2 (hf X hX).1 (hlag X hX))
    fun hs X hmax => nextInputs_of hp hs hmax (hf X hmax.1).2 (hf X hmax.1).1 (ha X hmax.1)
      (hnext hs X hmax)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Time
