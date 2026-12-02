-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsSchedule
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.LocalWords
import Lemmas.Hw.Step.CtaBar
import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Lemmas.Hw.Step.WarpLanes

public section

/-! # Cross-lane facts of the softmax and correction warps (`Ref/TraceCross.lean`)

The fields of `Iface.SoftFacts` and `Iface.CorrFacts` that relate one lane's counts to another
lane's, given the collective schedule (`RecvBefore` of a schedule `S` that the softmax and
correction warps follow):

* `lock_bias`: a softmax lane polls each Bias-full object as often as its warp's lane 0 arrives
  on the Bias-empty object: the stage barrier (`bar_partner`, `sb_inv`) or, if the lane exited,
  the tile's Bias rounds (`exit_bf`);
* `exit_stat`: an exiting softmax lane has made its correction partner's statistics syncs
  (`t.n + 1`; `corr_stat` from the correction warps' barrier schedule `corrBar`);
* `corr_end`: a CTA whose MMA lane issues an MMA has a tile, so its correction lanes return
  after the final O-full poll;
* `sync_not_final`, `o_access`: a correction lane's rescale rounds are the tile's
  (`corr_round`), so the softmax arrival a rescale sync meets is a round's, not the final one;
* `TraceSoft.softFacts_all`, `TraceCorr.corrFacts_all`: the bundles. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceCross
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The CTA-barrier partner of a lane of the warp**: a `bar` event of `g` that returned has, in
lane `h` of its warp, an arrival on the same barrier with the same ordinal, or `h` exited. -/
theorem bar_partner (hX : Consistent L kernel Assumptions.all m X) {g h x pc id : Nat}
    {cnt : Option Nat} {md : BarMode} (he : X.get (g, x) = some ⟨pc, .bar id cnt md⟩)
    (hret : x + 1 < (X.tr g).length) (hs : SameWarp L g h) :
    (∃ y pc' cnt' md', X.get (h, y) = some ⟨pc', .bar id cnt' md'⟩ ∧
      bars X h y id = bars X g x id) ∨ ∃ y pc', X.get (h, y) = some ⟨pc', .exit⟩ := by
  have hg : g < L.threads := hs.1.1
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hret' : Returned X (g, x) := by simp [Returned, he, Kind.resume, hret]
  have hmem : Need.node (fun x' => ∃ i, ∃ r : CtaBarrier.Record EvId, ∃ y,
      (X.barriers (g / L.block))[i]? = some r ∧ (g, x) ∈ r.refs ∧ x' = .thread y ∧
      y.1 = warpLane L g (laneOf L h) ∧ (y ∈ r.refs ∨ ∃ (j g' : Nat), j < i ∧
        (X.barriers (g / L.block))[j]? = some (CtaBarrier.Record.exit g' y))) ∈
      Needs L X (g, x) := by
    simp only [Needs, he, KindNeeds, ctaBarNeeds]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨warpLane L g (laneOf L h),
      List.mem_map.mpr ⟨laneOf L h, ?_, rfl⟩, rfl⟩
    have h1 := Nat.mod_lt h hb
    have hw := hs.2
    simp only [List.mem_range, warpSize, laneOf]
    have := Nat.div_add_mod (h % L.block) 32
    omega
  obtain ⟨_, -, i, r, y, hi, her, rfl, hy, hcase⟩ := hX.dependency.ready _ hret' _ hmem
  rw [Step.warpLane_of_sameWarp hs] at hy
  obtain ⟨yh, yk⟩ := y
  simp only at hy
  subst hy
  have hc := hX.ctaBar.grid_of_get hi
  have hsrc := (hX.ctaBar.2 _ hc).2.1 r (List.mem_of_getElem? hi)
  rcases hcase with hyr | ⟨j, g', -, hj⟩
  · left
    cases r with
    | exit g' e' =>
      exfalso
      simp only [CtaBarrier.Record.refs, List.mem_singleton] at her
      obtain ⟨-, -, pc', hget⟩ := hsrc
      rw [← her, he] at hget
      cases hget
    | arrival id' w cnt' lanes =>
      obtain ⟨last, hlast⟩ := (hX.ctaBar.2 _ hc).2.2
      obtain ⟨s, t, hat, hperf⟩ := CtaBarrier.run_at_record hlast hi
      have hl := CtaBarrier.perform_arrival_lanes hperf
      obtain ⟨pg, hpg, hpge⟩ := List.mem_map.mp her
      obtain ⟨ph, hph, hphe⟩ := List.mem_map.mp hyr
      obtain ⟨hpgb, hpgc, pcg, mg, hgetg⟩ := hsrc pg hpg
      obtain ⟨hphb, hphc, pch, mh, hgeth⟩ := hsrc ph hph
      rw [hpge] at hgetg hpgc
      rw [hphe] at hgeth hphc
      rw [he] at hgetg
      simp only [Option.some.injEq, Event.mk.injEq, Kind.bar.injEq] at hgetg
      obtain ⟨-, rfl, -, -⟩ := hgetg
      refine ⟨yk, pch, cnt', mh, hgeth, ?_⟩
      have hadm : (CtaBarrier.Record.arrival id w cnt' lanes).Admits id := rfl
      have e1 := cta_prefix_id_arrival_count hX hc hi her hat hpgb hpgc (hl.2.1 pg hpg).2.2 hadm
      have e2 := cta_prefix_id_arrival_count hX hc hi hyr hat hphb hphc (hl.2.1 ph hph).2.2 hadm
      rw [(hl.2.1 pg hpg).2.1, ← (hl.2.1 ph hph).2.1] at e1
      simp only [bars, pre]
      exact e2.symm.trans e1
  · right
    have hs' := (hX.ctaBar.2 _ hc).2.1 _ (List.mem_of_getElem? hj)
    obtain ⟨-, -, pc', hget⟩ := hs'
    exact ⟨yk, pc', hget⟩


/-! ## The stage barrier of a softmax lane -/

/-- The stage barrier (`bar.sync 11/12, 128`) of softmax lane `g`. -/
@[expose] def sbId (L : Launch) (g : Nat) : Nat := if Softmax.stg L g then 12 else 11

/-- The sites between a Bias-full poll and the stage barrier (the poll counted, the barrier not
yet). -/
@[expose] def dl : Softmax.Site → Nat
  | .bld _ _ | .fence _ | .bsync _ => 1
  | _ => 0

theorem dl_keep {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hb : ∀ b, d.site ≠ .wb b)
    (hs : ∀ b, d.site ≠ .bsync b) : dl d'.site = dl d.site := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [ne_eq, Softmax.Site.wb.injEq, Softmax.Site.bsync.injEq,
      forall_eq'] at hb hs <;>
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal,
      Softmax.Control.scanExit, Softmax.Control.loopHead, Softmax.Control.D.ite,
      Softmax.Control.passStart, Softmax.Control.scAt, Softmax.Control.word32,
      Softmax.Control.afterTiles, Softmax.afterLoads, Softmax.pstNext,
      Softmax.Control.afterRound, Softmax.Control.afterFirst, Softmax.Control.afterBias,
      Softmax.Control.afterPlain, Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [dl]

theorem bars_succ' {g j id : Nat} {e : Event} (he : X.get (g, j) = some e) :
    bars X g (j + 1) id = bars X g j id + b2n (Execution.isBarId id e) := by
  unfold bars pre
  rw [Thread.countP_succ he]
  cases h : Execution.isBarId id e <;> simp [b2n, h]

theorem nb_ne {g : Nat} (hw : warp L g < 8) : (Softmax.nbW L g).toNat ≠ sbId L g := by
  rw [nbW_eq hw]; unfold sbId; simp only [statId]; split <;> omega

/-- Away from the Bias-full poll and the stage barrier an event counts neither. -/
theorem ev_not {g : Nat} (hw : warp L g < 8) {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) (hb : ∀ b, d.site ≠ .wb b)
    (hs : ∀ b, d.site ≠ .bsync b) :
    Execution.isBarId (sbId L g) e = false ∧ okPoll (Softmax.bl L g 320) e = false := by
  have hnb := nb_ne (L := L) hw
  have h2 : (2 : Nat) ≠ sbId L g := by unfold sbId; split <;> omega
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [ne_eq, Softmax.Site.wb.injEq, Softmax.Site.bsync.injEq,
      forall_eq'] at hb hs <;>
    simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
      Softmax.tcLdOrUb] at hE <;> (try split at hE) <;>
    (obtain ⟨pc, kd⟩ := e) <;> simp only at hE <;>
    (repeat' (first | (obtain ⟨_, hE⟩ := hE) | (rcases hE with hE | hE))) <;>
    simp [Execution.isBarId, okPoll, sourceWaitSuccess, hnb, h2] <;>
    (try (rename_i h; obtain ⟨_, rfl⟩ := h; simp))
  all_goals (split <;> rename_i heq <;> simp only [Kind.wait.injEq] at heq <;>
    (try obtain ⟨rfl, -⟩ := heq) <;> simp [TraceSoft.bl_eq])


/-- The stage-barrier events before `k` of a lane at a startup state are none. -/
theorem sb_start (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {s : Startup.D}
    (hs : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s))) (hk : k < (X.tr g).length)
    (hno : NoUb X g (k + 1)) : bars X g (k + 1) (sbId L g) = 0 := by
  have h2 : (0 : Nat) ≠ sbId L g := by unfold sbId; split <;> omega
  suffices h : ∀ j ≤ k + 1, bars X g j (sbId L g) = 0 from h _ le_rfl
  intro j hj
  induction j with
  | zero => simp [bars, pre]
  | succ j ih =>
    obtain ⟨e', he'⟩ := Thread.get_of_lt (X := X) (g := g) (k := j) (by omega)
    obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) hs (j := j) (by omega)
    have hub := hno j (by omega) e' he'
    rw [bars_succ' he', ih (by omega)]
    rcases start_kinds hp hX he' hub hs' with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := e' <;> simp only at h <;> subst h <;>
      simp [Execution.isBarId, h2, b2n]

/-- **The stage-barrier ledger**: along a softmax lane, the stage-barrier events and the sites
between a Bias-full poll and the stage barrier make up the Bias-full polls. -/
theorem sb_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hw : warp L g < 8) {k : Nat} {d : Softmax.Control.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) : bars X g k (sbId L g) + dl d.site = (ctOf L X g k).Bf := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => NoUb X g k → bars X g k (sbId L g) + dl d.site = (ctOf L X g k).Bf) ?_ ?_
    k d hk hσ hno
  · intro k s e hs he _ hno
    have hz := zero_entry hp hX hw hs he
    rw [sb_start hp hX hs (List.getElem?_eq_some_iff.mp he).1 hno, hz.2.2.1]
    rfl
  · intro k d e d' hσ hP he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (Nat.lt_succ_self k) e he
    have hl := hP fun j hj => hno j (by omega)
    obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
    change Softmax.Control.succ p L g d e = some (some d') at hn
    rw [bars_succ' he, ctOf_succ he]
    simp only [tick]
    rcases d with ⟨site, v, kk, acc⟩
    cases site with
    | wb b =>
      obtain ⟨ok, hk⟩ := hE
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      simp only [Softmax.Control.succ] at hn
      cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ite_false, ite_true] at hn <;>
        subst hn <;> simp only [dl] at hl ⊢ <;>
        simp [Execution.isBarId, okPoll, sourceWaitSuccess, b2n, Softmax.pollOff] at hl ⊢ <;>
        omega
    | bsync b =>
      obtain ⟨pc, kd⟩ := e
      simp only [Softmax.Control.Ev] at hE
      subst hE
      simp only [Softmax.Control.succ, Softmax.Control.D.ite] at hn
      have hd' : dl d'.site = 0 := by
        split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> cases b <;> rfl
      rw [hd']
      simp only [dl] at hl
      simp [Execution.isBarId, okPoll, sourceWaitSuccess, b2n, sbId] at hl ⊢
      omega
    | _ =>
      have h1 := ev_not (p := p) hw hE (by simp) (by simp)
      rw [h1.1, h1.2, dl_keep hn (by simp) (by simp)]
      simpa [b2n] using hl

/-! ## The tile of a softmax lane -/

section Tile
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
variable {S : CollSched L}

theorem role_soft {g : Nat} (hw : warp L g < 8) : Role.ofWarp (Thread.warp L g) = .softmax := by
  have hw' : Thread.warp L g < 8 := hw
  unfold Role.ofWarp; simp [hw']

/-- **A softmax lane past the scheduler scan has a tile.** -/
theorem soft_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SoftSched p L S) {g : Nat} (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hw : warp L g < 8) {k : Nat} {d : Softmax.Control.D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hpost : TraceSoft.Post d.site) : ∃ t, Thread.tileMap p L (cta L g) = some t := by
  have hF := (sinv hp hX (Local.inputWords hp hX) hS hg (role_soft hw) k d hk.le hσ).2 hk
    (hrb k)
  obtain ⟨R, bal, hC, -, -⟩ := fits_post hF hpost
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨b, hW, -⟩ := pick_vals hp hc hC.1.1.pre
  exact ⟨_, Thread.tileMap_eq hc hW⟩

/-- **A softmax lane with a tile does not return from the first pass.** -/
theorem exit_late (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SoftSched p L S) {g : Nat} (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hw : warp L g < 8) {k : Nat} {d : Softmax.Control.D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L g) = some t) (hs : d.site = .exit false) :
    False := by
  have hF := (sinv hp hX (Local.inputWords hp hX) hS hg (role_soft hw) k d hk.le hσ).2 hk
    (hrb k)
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  have hP := ((scan_tile hp hc).1 t hT).1
  have hs' : (toE d).site = .exit false := by simp only [toE, hs, siteE]
  simp only [Fits, hs'] at hF
  obtain ⟨n0, v0, -, R, hE, h⟩ := hF
  obtain rfl := endR_eq hp hE
  rcases h with ⟨hgx, -, -⟩ | ⟨bal, hB, -, -, -, hnp⟩
  · rw [hP.2.2.1] at hgx; cases hgx
  · obtain rfl := hB.unique (balOf_balv _)
    exact hnp rfl hP

end Tile

/-! ## The second pass follows the final statistics -/

/-- The sites of the second scheduler pass and the return after it. -/
@[expose] def lateOf : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => Softmax.Scan.late k
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false

theorem late_pred {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : lateOf d'.site = true) :
    lateOf d.site = true ∨ d.site = .finarr := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ, Softmax.Control.afterTotal,
      Softmax.Control.scanExit, Softmax.Control.loopHead, Softmax.Control.D.ite,
      Softmax.Control.passStart, Softmax.Control.scAt, Softmax.Control.word32,
      Softmax.Control.afterTiles, Softmax.afterLoads, Softmax.pstNext,
      Softmax.Control.afterRound, Softmax.Control.afterFirst, Softmax.Control.afterBias,
      Softmax.Control.afterPlain, Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [lateOf, Softmax.Scan.late, Softmax.loopOf]

/-- **A second-pass state follows a final statistics arrival.** -/
theorem late_fin {g : Nat} :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      lateOf d.site = true → ∃ j < k, ∃ d0 : Softmax.Control.D,
        Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d0⟩)) ∧
        d0.site = .finarr := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [Thread.stateAt_zero_br] at h; simp at h
  | succ k ih =>
    intro d hk hσ hl
    have hd : d.site ≠ .setmax := by intro h; rw [h] at hl; cases hl
    obtain ⟨n', d0, e, hn', hσ0, he, hs⟩ := back hσ hk hd
    have hnk : n' = k := by omega
    subst hnk
    rcases late_pred hs hl with h | h
    · obtain ⟨j, hj, d1, h1, h2⟩ := ih d0 (by omega) hσ0 h
      exact ⟨j, by omega, d1, h1, h2⟩
    · exact ⟨n', by omega, d0, hσ0, h⟩

/-! ## Lane-uniform Bias rounds -/

theorem biasRounds_warp {g h : Nat} (hw : warp L g = warp L h) (t : Iface.Tile) :
    biasRounds p L g t = biasRounds p L h t := by
  have : g % L.block / 32 = h % L.block / 32 := hw
  simp only [biasRounds, sbOf, Softmax.stg, Softmax.warpW, this]

theorem sbId_warp {g h : Nat} (hw : warp L g = warp L h) : sbId L g = sbId L h := by
  have : g % L.block / 32 = h % L.block / 32 := hw
  simp only [sbId, Softmax.stg, Softmax.warpW, this]

/-- A successful credit poll is made at `wq`, a round's closing poll or the second pass's end. -/
theorem credit_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) (hc : okPoll (Softmax.bl L g 192) e = true) :
    d.site = .wq ∨ (∃ r, d.site = .pwend r) ∨ ∃ l, d.site = .wend l := by
  obtain ⟨pc, kd⟩ := e
  have hw : ∃ par acq sc, kd = .wait (Softmax.bl L g 192) par true acq sc := by
    simp only [okPoll, sourceWaitSuccess] at hc
    split at hc
    · simp only [decide_eq_true_eq] at hc
      subst hc; exact ⟨_, _, _, rfl⟩
    · cases hc
  obtain ⟨par, acq, sc, rfl⟩ := hw
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb] at hE <;> (try split at hE) <;> simp_all [TraceSoft.bl_eq]

/-- The predecessor of a Bias-empty arrival site is the stage barrier. -/
theorem barr_pred {g : Nat} {d d' : Softmax.Control.D} {e : Event} {b : Bool}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : d'.site = .barr b) :
    d.site = .bsync b := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ, Softmax.Control.afterTotal,
      Softmax.Control.scanExit, Softmax.Control.loopHead, Softmax.Control.D.ite,
      Softmax.Control.passStart, Softmax.Control.scAt, Softmax.Control.word32,
      Softmax.Control.afterTiles, Softmax.afterLoads, Softmax.pstNext,
      Softmax.Control.afterRound, Softmax.Control.afterFirst, Softmax.Control.afterBias,
      Softmax.Control.afterPlain, Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all

/-- A stage-barrier event is made at the stage barrier. -/
theorem sb_site {g : Nat} (hw : warp L g < 8) {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) (hb : Execution.isBarId (sbId L g) e = true) :
    ∃ b, d.site = .bsync b := by
  by_contra hn
  have hs : ∀ b, d.site ≠ .bsync b := fun b h => hn ⟨b, h⟩
  have hw' : ∀ b, d.site ≠ .wb b := by
    intro b h
    rcases d with ⟨site, v, k, acc⟩
    simp only at h; subst h
    obtain ⟨ok, hk⟩ := hE
    obtain ⟨pc, kd⟩ := e
    simp only at hk; subst hk
    simp [Execution.isBarId] at hb
  rw [(ev_not (p := p) hw hE hw' hs).1] at hb
  cases hb

section Exit
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
variable {S : CollSched L}

/-- **An exited softmax lane made the Bias-full poll of each of its first and Bias rounds.** -/
theorem exit_bf (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S) {h : Nat}
    (hrb : ∀ k, RecvBefore L X S h k) (hh : h < L.threads) (hw : warp L h < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L h) = some t) {y pc : Nat}
    (hy : X.get (h, y) = some ⟨pc, .exit⟩) {u : Nat} (hu : u ≤ biasRounds p L h t) :
    u + 1 ≤ polls L X h (X.tr h).length (.biasFull (sfOf L h)) := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  have hyl : y < (X.tr h).length := (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨dy, hσy⟩ := soft_state hp hX ht hw hy (fun f h => by cases h) (by simp)
  obtain ⟨hEy, -⟩ := ev_at hp hX hh hy (fun f h => by cases h) hσy
  have hsy : ∃ l, dy.site = .exit l := by
    rcases dy with ⟨site, v, k, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
      Softmax.tcLdOrUb] at hEy
    simp_all
  obtain ⟨l, hl⟩ := hsy
  cases l
  · exact (exit_late hp hX hS hrb hh hw hyl hσy hT hl).elim
  -- the final statistics before the exit
  have hFin : ∀ i (di : Softmax.Control.D), i ≤ (X.tr h).length →
      Frame.stateAt (Thread.ctl p L) X h i = some (some (.inr ⟨.softmax, di⟩)) →
      lateOf di.site = true → 1 ≤ t.n ∧ t.n + 1 ≤ (ctOf L X h i).C := by
    intro i di hi hσi hli
    obtain ⟨j, hj, d0, hσ0, hs0⟩ := late_fin i di hi hσi hli
    obtain ⟨e0, he0⟩ := Thread.get_of_lt (X := X) (g := h) (k := j) (by omega)
    have hF := fin_of hp hX hI hU hS hrb hh hw hT (by omega) hσ0 (noUb_of hX he0)
      (by rw [hs0]; trivial)
    have hm := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 192)) (X.tr h)
      (show j ≤ i by omega)
    have h1 := hF.1
    have h2 := hF.2.2.1
    simp only [ctOf, ctL] at h2 hm ⊢
    omega
  have hC := hFin y dy hyl.le hσy (by rw [hl]; rfl)
  have hCl := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 192)) (X.tr h)
    (show y ≤ (X.tr h).length by omega)
  have hbr : biasRounds p L h t ≤ t.n - 1 := by unfold biasRounds; omega
  obtain ⟨i, e, hi, he, hpe, hci⟩ := V5.Core.exists_nthEv (X := X) (g := h)
    (p := okPoll (Softmax.bl L h 192)) (k := (X.tr h).length) (n := u + 1) (by
      simp only [ctOf, ctL] at hC; omega)
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hf
    obtain ⟨pc', kd⟩ := e
    simp only at hf; subst hf
    simp [okPoll, sourceWaitSuccess] at hpe
  have hns : ¬ ((∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
      (∃ msk inst ld, e.kind = .elect msk inst ld) ∨ (∃ ml c, e.kind = .mbInit ml c) ∨
      e.kind = .fenceMbarInit ∨ e.kind = .bar 0 none .sync) := by
    obtain ⟨pc', kd⟩ := e
    cases kd <;> simp_all [okPoll, sourceWaitSuccess]
  obtain ⟨di, hσi⟩ := soft_state hp hX ht hw he hub hns
  obtain ⟨hEi, -⟩ := ev_at hp hX hh he hub hσi
  have hLi := led_at hp hX hh hw hσi he
  have hCi : (ctOf L X h i).C = u + 1 := hci
  have hBf : u + 1 ≤ (ctOf L X h i).Bf := by
    rcases credit_site hEi hpe with hs | ⟨r, hs⟩ | ⟨l, hs⟩
    · simp only [Led, hs] at hLi
      have := hLi.2.1; omega
    · simp only [Led, hs] at hLi
      obtain ⟨u', hR, hK⟩ := hLi
      have hu' : u' = u := by have := hR.2.1; omega
      subst hu'
      obtain ⟨u'', hc'', -, -, -, hpl⟩ := round_of hp hX hI hU hS hrb hh hw hT hi.le hσi
        (noUb_of hX he) (r := r) (by rw [hs]; rfl)
      have hu'' : u'' = u' := by have := hR.2.1; omega
      subst hu''
      cases r with
      | first => simp only [Kd, jOf] at hK; omega
      | bias => simp only [Kd, jOf] at hK; omega
      | plain => exact absurd (hpl.mp rfl) (by omega)
    · cases l
      · simp only [Led, hs] at hLi
        have := hLi.1.2.1; omega
      · have := hFin i di hi.le hσi (by rw [hs]; rfl)
        omega
  have hm := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 320)) (X.tr h)
    (show i ≤ (X.tr h).length by omega)
  rw [← ct_Bf hw]
  simp only [ctOf, ctL] at hBf hm ⊢
  omega

end Exit

section Lock
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
variable {S : CollSched L}

/-- **`SoftFacts.lock_bias`**: the lanes of a softmax warp poll each Bias-full object at least
as often as its lane 0 arrives on the Bias-empty object (the stage barrier between them; a lane
that exited made all of its tile's Bias rounds). -/
theorem lock_bias (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
      warp L g = warp L h → IsSoft L h →
      arrs L X g (X.tr g).length (.biasEmpty st) ≤ polls L X h (X.tr h).length (.biasFull st) := by
  intro g h st hg hh hc hwe hsh
  have hwh : warp L h < 8 := hsh
  have hwg : warp L g < 8 := hwe ▸ hwh
  by_cases h0 : arrs L X g (X.tr g).length (.biasEmpty st) = 0
  · omega
  obtain ⟨a, e, ha, he, hfe, hca⟩ := V5.Core.exists_nthEv (X := X) (g := g)
    (p := arrivesOn ((Mb.biasEmpty st).loc L (cta L g))) (k := (X.tr g).length)
    (n := arrs L X g (X.tr g).length (.biasEmpty st) - 1) (by
      simp only [arrs, arrivals, pre] at h0 ⊢; omega)
  have hk : ∃ tx c rel sc, e.kind = .arrive ((Mb.biasEmpty st).loc L (cta L g)) tx c rel sc := by
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [arrivesOn, sourceArrive] at hfe
    exact ⟨_, _, _, _, by rw [hfe]⟩
  obtain ⟨tx, cc, rel, sc, hk⟩ := hk
  obtain ⟨hA, -⟩ := hring.arrive hg he hk
  obtain ⟨-, hst⟩ := hA
  have hstg : st = sfOf L h := by
    apply Fin.ext
    have : softStage L g = softStage L h := by unfold softStage; rw [hwe]
    show st.val = softStage L h % 2
    unfold softStage at *; omega
  subst hstg
  obtain ⟨hlt, -⟩ := bias_gate (p := p) hp hX ht hring hg he hk
  -- the stage barrier before the arrival
  obtain ⟨d, hsat, hsite⟩ := arr_at hp hX ht hg hwg he hk
  rcases hsite with ⟨⟨b, hb⟩, -⟩ | ⟨-, hb⟩ | ⟨-, hb⟩
  rotate_left
  · cases hb
  · cases hb
  have hal : a < (X.tr g).length := ha
  obtain ⟨x, d0, e0, rfl, hσ0, he0, hs0⟩ := back hsat.hσ hal.le (by rw [hb]; simp)
  have hb0 := barr_pred hs0 hb
  have hub0 := noUb_of hX he (x) (by omega) e0 he0
  obtain ⟨hE0, -⟩ := ev_at hp hX hg he0 hub0 hσ0
  have hk0 : e0.kind = .bar (sbId L g) (some 128) .sync := by
    rcases d0 with ⟨site, v, kk, acc⟩
    simp only at hb0; subst hb0
    exact hE0
  have hsb := sb_inv hp hX hg hwg (show x ≤ (X.tr g).length by omega) hσ0 (noUb_of hX he0)
  rw [hb0] at hsb
  simp only [dl] at hsb
  -- the counts at the arrival
  have hBfa : polls L X g (x + 1) (.biasFull (sfOf L g)) = (ctOf L X g x).Bf := by
    rw [← ct_Bf hwg, ctOf_succ he0]
    obtain ⟨pc0, kd0⟩ := e0
    simp only at hk0; subst hk0
    rw [tick_bar]
  have hsf : sfOf L g = sfOf L h := by
    apply Fin.ext; show softStage L g % 2 = softStage L h % 2; unfold softStage; rw [hwe]
  have hna : arrs L X g (X.tr g).length (.biasEmpty (sfOf L h)) =
      arrs L X g (x + 1) (.biasEmpty (sfOf L h)) + 1 := by
    simp only [arrs, arrivals, pre] at hca h0 ⊢; omega
  rw [hsf] at hBfa
  rw [hna]
  have hg1 : arrs L X g (x + 1) (.biasEmpty (sfOf L h)) + 1 ≤ (ctOf L X g x).Bf := by
    rw [← hBfa]; exact hlt
  -- the partner lane at the stage barrier
  have hsw : SameWarp L g h := ⟨⟨hg, hh, hc⟩, hwe⟩
  obtain ⟨pc0, kd0⟩ := e0
  simp only at hk0; subst hk0
  rcases bar_partner hX he0 hal hsw with ⟨y, pcy, cy, my, hy, hby⟩ | ⟨y, pcy, hy⟩
  · -- the partner's stage barrier
    have hns : ¬ ((∃ md a b c r o, (Event.mk pcy (.bar (sbId L g) cy my)).kind =
          .shfl md a b c r o) ∨
        (∃ msk inst ld, (Event.mk pcy (.bar (sbId L g) cy my)).kind = .elect msk inst ld) ∨
        (∃ ml c, (Event.mk pcy (.bar (sbId L g) cy my)).kind = .mbInit ml c) ∨
        (Event.mk pcy (.bar (sbId L g) cy my)).kind = .fenceMbarInit ∨
        (Event.mk pcy (.bar (sbId L g) cy my)).kind = .bar 0 none .sync) := by
      simp only [reduceCtorEq, exists_false, false_or, Kind.bar.injEq, not_and]
      intro h0; unfold sbId at h0; split at h0 <;> omega
    have hubY : ∀ f, (Event.mk pcy (.bar (sbId L g) cy my)).kind ≠ .ub f := fun f h => by
      cases h
    obtain ⟨dy, hσy⟩ := soft_state hp hX ht hwh hy hubY hns
    obtain ⟨hEy, -⟩ := ev_at hp hX hh hy hubY hσy
    rw [sbId_warp hwe] at hEy hby hy
    obtain ⟨by', hby'⟩ := sb_site hwh hEy (by simp [Execution.isBarId])
    have hyl : y < (X.tr h).length := (List.getElem?_eq_some_iff.mp hy).1
    have hsy := sb_inv hp hX hh hwh hyl.le hσy (noUb_of hX hy)
    rw [hby'] at hsy
    simp only [dl] at hsy
    rw [sbId_warp hwe] at hsb
    have hm : (ctOf L X h y).Bf ≤ (ctOf L X h (X.tr h).length).Bf :=
      V5.Core.countP_take_mono (okPoll (Softmax.bl L h 320)) (X.tr h)
        (show y ≤ (X.tr h).length by omega)
    rw [← ct_Bf hwh]
    omega
  · -- the partner exited: it made all of its tile's Bias rounds
    obtain ⟨t, hT⟩ := soft_tile hp hX hS (hrb g hg) hg hwg (show x < (X.tr g).length by omega)
      hσ0 (by rw [hb0]; trivial)
    have hL := led_at hp hX hg hwg hσ0 he0
    simp only [Led, hb0] at hL
    obtain ⟨u, hR, hK⟩ := hL
    obtain ⟨u', hc', -, hf, hbi, -⟩ := round_of hp hX (Local.inputWords hp hX)
      (Local.usedKWords' hp hX) hS (hrb g hg) hg hwg hT (show x ≤ (X.tr g).length by omega)
      hσ0 (noUb_of hX he0) (r := Softmax.rdOf b) (by rw [hb0]; rfl)
    have hu : u' = u := by have := hR.2.1; omega
    subst hu
    have hBf : (ctOf L X g x).Bf = u' + 1 ∧ u' ≤ biasRounds p L g t := by
      cases b
      · simp only [Softmax.rdOf, Bool.false_eq_true, ite_false, Kd] at hK hf
        exact ⟨by omega, by have := hf.mp trivial; omega⟩
      · simp only [Softmax.rdOf, ite_true, Kd] at hK hbi
        exact ⟨by omega, (hbi.mp trivial).2⟩
    rw [hc] at hT
    have := exit_bf hp hX ht hS (hrb h hh) hh hwh hT hy
      (u := u') (by rw [← biasRounds_warp hwe]; exact hBf.2)
    omega

end Lock

/-! ## The statistics syncs: correction lanes against softmax lanes -/

section Stat
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- The statistics syncs of stage `st` among the first `B` CTA-barrier events of the schedule
`corrBar` (with `N` rescale rounds; none without a tile). -/
@[expose] def statCap (pk : Bool) (N st B : Nat) : Nat :=
  if pk then (if B ≤ 2 + st then 0 else (min B (6 + 2 * N) - 1 - st) / 2) else 0

theorem cta_lt {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have : g < L.grid * L.block := hg
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)

theorem corrBar_cases (c w n : Nat) :
    (n = 0 ∧ corrBar p L c w n = .bar barStart none .sync) ∨
    (n = 1 ∧ corrBar p L c w n = .bar 2 (some 416) .sync) ∨
    (picks p c = true ∧ n < 6 + 2 * nR p L (c * L.block) ∧ 2 ≤ n ∧
      corrBar p L c w n = .bar (statId ((n - 2) % 2) (w % 4)) (some 64) .sync) ∨
    corrBar p L c w n = .bar 2 (some 416) .arrive := by
  unfold corrBar
  split_ifs with h0 h1 h2
  · exact .inl ⟨h0, rfl⟩
  · exact .inr (.inl ⟨h1, rfl⟩)
  · exact .inr (.inr (.inl ⟨h2.1, h2.2, by omega, rfl⟩))
  · exact .inr (.inr (.inr rfl))

/-- **A correction lane's statistics syncs of a stage** follow `corrBar`: at most `statCap`. -/
theorem corr_stat (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads)
    (hc : IsCorr L y) {st : Nat} (hst : st < 2) :
    ∀ k ≤ (X.tr y).length, bars X y k (statId st (Thread.warp L y % 4)) ≤
      statCap (picks p (cta L y)) (nR p L (cta L y * L.block)) st
        ((pre X y k).countP isBarEv) := by
  have hr : Role.ofWarp (Thread.warp L y) = .correction := TraceCorr.role_corr hc
  have hrow := barRow (pr := pr) hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords' hp hX g k pc b bs hb he) hS
  intro k
  induction k with
  | zero => intro _; simp [bars, pre]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := y) (k := k) (by omega)
    have hB := Thread.countP_succ (X := X) he isBarEv
    have hF := Thread.countP_succ (X := X) he (isBarId (statId st (Thread.warp L y % 4)))
    simp only [bars, pre] at ih ⊢
    rw [hB, hF]
    by_cases hb : isBarEv e = true
    · obtain ⟨pc, kd⟩ := e
      have hk' : ∃ id cnt md, kd = .bar id cnt md := by
        cases kd <;> simp [isBarEv] at hb; exact ⟨_, _, _, rfl⟩
      obtain ⟨id, cnt, md, rfl⟩ := hk'
      have hub : ∀ f, (Event.mk pc (.bar id cnt md)).kind ≠ .ub f := fun f h => by cases h
      have hmono : statCap (picks p (cta L y)) (nR p L (cta L y * L.block)) st
          (((X.tr y).take k).countP isBarEv) ≤
          statCap (picks p (cta L y)) (nR p L (cta L y * L.block)) st
          (((X.tr y).take k).countP isBarEv + 1) := by
        unfold statCap; split_ifs <;> omega
      have hfin : ∀ id', id' ≠ statId st (Thread.warp L y % 4) → id = id' →
          ((X.tr y).take k).countP (isBarId (statId st (Thread.warp L y % 4))) +
            (if isBarId (statId st (Thread.warp L y % 4)) ⟨pc, .bar id cnt md⟩ = true then 1
              else 0) ≤
          statCap (picks p (cta L y)) (nR p L (cta L y * L.block)) st
            (((X.tr y).take k).countP isBarEv +
              if isBarEv ⟨pc, .bar id cnt md⟩ = true then 1 else 0) := by
        rintro id' hne rfl
        simp only [isBarEv, Execution.isBarId, ite_true, beq_iff_eq, hne,
          ite_false, Nat.add_zero]
        omega
      rcases Thread.role_at hp hX ht he hub hr with ⟨s, hs⟩ | ⟨d, hσ⟩
      · rcases TraceStart.start_kind hp hX hy he hub ⟨s, hs⟩ with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
        simp only [Kind.bar.injEq] at h
        exact hfin _ (by simp only [barStart, statId]; omega) h.1
      · have hkind := hrow y k _ hy ⟨hr, d, hσ⟩ hrb he hb
        simp only [pre] at hkind
        generalize hn : (((X.tr y).take k).countP isBarEv) = n at *
        rcases corrBar_cases (p := p) (L := L) (cta L y) (Thread.warp L y) n with
          ⟨-, h⟩ | ⟨-, h⟩ | ⟨h2, h2', h2'', h⟩ | h <;> rw [h] at hkind <;>
          simp only [Kind.bar.injEq] at hkind
        · exact hfin _ (by simp only [barStart, statId]; omega) hkind.1
        · exact hfin _ (by simp only [statId]; omega) hkind.1
        rotate_left
        · exact hfin _ (by simp only [statId]; omega) hkind.1
        by_cases he2 : (n - 2) % 2 = st
        · obtain ⟨hid, -, -⟩ := hkind
          subst hid
          have e1 : isBarEv ⟨pc, .bar (statId ((n - 2) % 2) (Thread.warp L y % 4)) cnt md⟩ =
              true := rfl
          have e2 : isBarId (statId st (Thread.warp L y % 4))
              ⟨pc, .bar (statId ((n - 2) % 2) (Thread.warp L y % 4)) cnt md⟩ = true := by
            simp [Execution.isBarId, he2]
          rw [e1, e2]
          simp only [ite_true]
          simp only [statCap, h2, ite_true] at ih ⊢
          split_ifs at ih ⊢ <;> omega
        · exact hfin _ (by simp only [statId]; omega) hkind.1
    · simp only [Bool.not_eq_true] at hb
      have : isBarId (statId st (Thread.warp L y % 4)) e = false := by
        obtain ⟨pc, kd⟩ := e
        cases kd <;> simp_all [isBarEv, Execution.isBarId]
      simp only [hb, this]
      exact ih

end Stat

section ExitStat
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

theorem statCap_le (pk : Bool) (N st B : Nat) (hst : st < 2) :
    statCap pk N st B ≤ if pk then N + 2 else 0 := by
  unfold statCap; split_ifs <;> omega

/-- A CTA without a tile does not pick one. -/
theorem picks_none (hp : Pre p L m) {c : Nat} (hc : c < L.grid)
    (h : Thread.tileMap p L c = none) : picks p c = false := by
  have h2 := (scan_tile hp hc).2 h
  simp [picks, votes, h2]

/-- **The softmax lanes' statistics arrivals at their exit**: `t.n + 1` (one per round and the
final one). -/
theorem soft_exit_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S) {g : Nat}
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : warp L g < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L g) = some t) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    t.n + 1 ≤ bars X g k (statId (softStage L g) (warp L g % 4)) := by
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dy, hσy⟩ := soft_state hp hX ht hw he (fun f h => by cases h) (by simp)
  obtain ⟨hEy, -⟩ := ev_at hp hX hg he (fun f h => by cases h) hσy
  have hsy : ∃ l, dy.site = .exit l := by
    rcases dy with ⟨site, v, kk, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
      Softmax.tcLdOrUb] at hEy
    simp_all
  obtain ⟨l, hl⟩ := hsy
  cases l
  · exact (exit_late hp hX hS hrb hg hw hkl hσy hT hl).elim
  obtain ⟨j, hj, d0, hσ0, hs0⟩ := late_fin k dy hkl.le hσy (by rw [hl]; rfl)
  obtain ⟨e0, he0⟩ := Thread.get_of_lt (X := X) (g := g) (k := j) (by omega)
  have hF := fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hrb hg hw hT
    (by omega) hσ0 (noUb_of hX he0) (by rw [hs0]; trivial)
  have hub0 := noUb_of hX he (j) (by omega) e0 he0
  obtain ⟨hE0, -⟩ := ev_at hp hX hg he0 hub0 hσ0
  have hk0 : e0.kind = .bar (Softmax.nbW L g).toNat (some 64) .arrive := by
    rcases d0 with ⟨site, v, kk, acc⟩
    simp only at hs0; subst hs0
    exact hE0
  have hN : (ctOf L X g (j + 1)).N = t.n + 1 := by
    rw [ctOf_succ he0]
    obtain ⟨pc0, kd0⟩ := e0
    simp only at hk0; subst hk0
    rw [tick_bar]
    have := hF.2.2.2.1
    simp [b2n]; omega
  have hm : (ctOf L X g (j + 1)).N ≤ (ctOf L X g k).N :=
    V5.Core.countP_take_mono (Execution.isBarId (Softmax.nbW L g).toNat) (X.tr g)
      (show j + 1 ≤ k by omega)
  rw [← ct_N hw]
  omega

/-- **`SoftFacts.exit_stat`**: an exiting softmax lane has made at least the statistics syncs of
its correction partner (both make one per round and a final one: `t.n + 1`). -/
theorem exit_stat (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {g k pc y}, g < L.threads → IsSoft L g → At X g k ⟨pc, .exit⟩ → y < L.threads →
      IsCorr L y → cta L y = cta L g → warp L y - 8 = warp L g % 4 →
      bars X y (X.tr y).length (statId (softStage L g) (warp L g % 4)) ≤
        bars X g k (statId (softStage L g) (warp L g % 4)) := by
  intro g k pc y hg hsg he hy hcy hc hq
  have hwg : warp L g < 8 := hsg
  have hst : softStage L g < 2 := by unfold softStage; omega
  have hq' : Thread.warp L y % 4 = warp L g % 4 := by
    have := hcy.1; have := hcy.2
    show warp L y % 4 = _
    omega
  have hcs := corr_stat (pr := pr) hp hX ht hSc (hrb y hy) hy hcy hst _ le_rfl
  rw [hq'] at hcs
  have hcap := statCap_le (picks p (cta L y)) (nR p L (cta L y * L.block)) (softStage L g)
    ((pre X y (X.tr y).length).countP isBarEv) hst
  rw [hc] at hcs hcap
  cases hT : Thread.tileMap p L (cta L g) with
  | none =>
    have hpk : picks p (cta L g) = false := picks_none hp (cta_lt hg) hT
    simp only [statCap, hpk, Bool.false_eq_true, ite_false] at hcs
    omega
  | some t =>
    have hsb := soft_exit_bars hp hX ht hS (hrb g hg) hg hwg hT he
    have hcy' : Thread.tileMap p L (y / L.block) = some t := by
      rw [show y / L.block = cta L g from hc]; exact hT
    have hN := corr_rounds hp hy hcy'
    rw [nR_block hp y] at hN
    have hN' : nR p L (cta L g * L.block) = t.n - 1 := by rw [← hc]; exact hN
    rw [hN'] at hcs
    have : 1 ≤ t.n := (Thread.tileOk hp hT).2.blocks
    simp only [statCap] at hcs
    split_ifs at hcs <;> omega

end ExitStat

section CorrEnd
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma (MmaSched mfits_elim piS_pipe pipe_early pi_site)
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- **A CTA whose MMA lane issues an MMA has a tile** (`TraceScanMma.mma_tile` from the issuing
lane's role). -/
theorem mma_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : MmaSched p L S) {h : Nat}
    (hrb : ∀ k, RecvBefore L X S h k) (hh : h < L.threads) (hw : IsMma L h) {j : Nat}
    {e : Event} (he : X.get (h, j) = some e) (hm : isMmaEv e = true) :
    ∃ t, Thread.tileMap p L (cta L h) = some t := by
  obtain ⟨hs, hnk, hub⟩ := TraceMma.mmaEv_kind hm
  have hq := TraceMma.in_mma hp hX ht hh hw he hub hnk
  have hr := hq.1
  obtain ⟨σ, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq he hub hs
  have hLen : j < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k0, -, hstep⟩ := TraceScanMma.inv hp hX (Local.inputWords hp hX)
    (Local.usedKWords' hp hX) hS hh hr j _ hLen.le hσ
  have hFit := (hstep hLen (hrb j)).1
  have hSite := TraceMma.ev_mma hev hm
  have hPipe : σ.site.pipe = true := by
    cases hs : σ.site <;> simp_all [TraceMma.mmSite, Mma.Site.pipe]
  have hEarly := (pipe_early hPipe).1
  obtain ⟨ns, -, hF, -⟩ := mfits_elim hEarly hFit
  have hReady := piS_pipe hPipe
  simp only [TraceScan.Fits, pi_site, hReady] at hF
  obtain ⟨R, bal, ⟨⟨hPick, -⟩, -⟩, -⟩ := hF
  have hc := cta_lt hh
  obtain ⟨b, hWork, -⟩ := pick_vals hp hc hPick.pre
  exact ⟨_, Thread.tileMap_eq hc hWork⟩

/-- **`CorrFacts.corr_end`**: in a CTA whose MMA lane issues an MMA (so with a tile), a correction
lane's second barrier-2 event is its return's, after the final stage's O-full poll. -/
theorem corr_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hSm : MmaSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {g h i j pc cnt md e}, g < L.threads → h < L.threads → IsCorr L g → IsMma L h →
      cta L g = cta L h → At X g i ⟨pc, .bar barTmem cnt md⟩ → bars X g i barTmem = 1 →
      At X h j e → isMmaEv e = true → 1 ≤ polls L X g i (.oFull 0) := by
  intro g h i j pc cnt md e hg hh hcg hmh hc hi hb1 hj hm
  obtain ⟨t, hT⟩ := mma_tile hp hX ht hSm (hrb h hh) hh hmh hj hm
  rw [← hc] at hT
  have hr : Role.ofWarp (Thread.warp L g) = .correction := TraceCorr.role_corr hcg
  have hub : ∀ f, (Event.mk pc (.bar barTmem cnt md)).kind ≠ .ub f := fun f h => by cases h
  rcases Thread.role_at hp hX ht hi hub hr with ⟨s, hs⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg hi hub ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
    simp only [Kind.bar.injEq] at h
    exact absurd h.1 (by simp [barTmem, barStart])
  obtain ⟨hF, hev, -⟩ := cfits_at (pr := pr) hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords' hp hX g k pc b bs hb he) hSc hg hr hσ
    (hrb g hg i) hi hub
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨-, R, hR⟩ := TraceCorr.ledgerAt hp hX hg hil.le hσ (noUb_of hX hi)
  have hb2 : bars X g i barTmem = TraceCorr.cnt d.site R .b2 := hR .b2
  have ho : polls L X g i (.oFull 0) = TraceCorr.cnt d.site R (.oF 0) := hR (.oF 0)
  rcases TraceCorr.bar_site hev with ⟨hs, -⟩ | ⟨⟨l, hs⟩, -⟩ | ⟨hs, hid, -⟩
  · rw [hs] at hb2; simp [TraceCorr.cnt, TraceCorr.vec] at hb2; omega
  · cases l
    · exfalso
      obtain ⟨r, nv', hFit, -⟩ := hF
      have hs' : (TraceScan.Corr.toE d).site = .exit false := by
        simp only [TraceScan.Corr.toE, hs, TraceScan.Corr.siteE]
      simp only [Fits, hs'] at hFit
      obtain ⟨n0, v0, -, R', hE, h⟩ := hFit
      have hP := ((scan_tile hp (cta_lt hg)).1 t hT).1
      obtain rfl := endR_eq hp hE
      rcases h with ⟨hgx, -, -⟩ | ⟨bal, hB, -, -, -, hnp⟩
      · rw [hP.2.2.1] at hgx; cases hgx
      · obtain rfl := hB.unique (balOf_balv _)
        exact hnp rfl hP
    · rw [ho, hs]
      simp [TraceCorr.cnt, TraceCorr.vec]
  · exfalso
    have := TraceCorr.nb_ge hcg (Correction.barK d.site)
    simp only [barTmem] at hid
    omega

end CorrEnd

section CorrBars
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

theorem isBarEv_bar {pc id : Nat} {c : Option Nat} {md : BarMode} :
    isBarEv ⟨pc, .bar id c md⟩ = true := rfl

theorem isBarId_bar {pc id id' : Nat} {c : Option Nat} {md : BarMode} :
    (isBarId id' ⟨pc, .bar id c md⟩ = true) = (id = id') := by
  simp [Execution.isBarId]

theorem bar_split {e : Event} {a b c d : Nat} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ pc id cnt md, e = ⟨pc, .bar id cnt md⟩ → id = a ∨ id = b ∨ id = c ∨ id = d) :
    (if isBarEv e = true then 1 else 0) = (if isBarId a e = true then 1 else 0) +
      (if isBarId b e = true then 1 else 0) + (if isBarId c e = true then 1 else 0) +
      (if isBarId d e = true then 1 else 0) := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    rcases h pc id cnt md rfl with rfl | rfl | rfl | rfl <;>
      simp [isBarEv, Execution.isBarId, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
        had.symm, hbc.symm, hbd.symm, hcd.symm]
  | _ => simp [isBarEv, Execution.isBarId]

/-- **A correction lane's CTA-barrier events by barrier**: the startup's barrier 0, barrier 2 and
the two statistics barriers. -/
theorem corr_bcnt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {y : Nat} (hy : y < L.threads) (hc : IsCorr L y) :
    ∀ k ≤ (X.tr y).length, bcnt X y k = bars X y k barStart + bars X y k barTmem +
      bars X y k (statId 0 (warp L y - 8)) + bars X y k (statId 1 (warp L y - 8)) := by
  have h8 := hc.1
  intro k
  induction k with
  | zero => intro _; simp [bcnt, bars, pre]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := y) (k := k) (by omega)
    simp only [bcnt, bars, pre] at ih ⊢
    rw [Thread.countP_succ he, Thread.countP_succ he, Thread.countP_succ he,
      Thread.countP_succ he, Thread.countP_succ he]
    have hid : ∀ pc id cnt md, e = ⟨pc, .bar id cnt md⟩ → id = barStart ∨ id = barTmem ∨
        id = statId 0 (warp L y - 8) ∨ id = statId 1 (warp L y - 8) := by
      rintro pc id cnt md rfl
      rcases Thread.start_or_role hp hX ht he (by simp) with hs | hq
      · rcases TraceStart.start_kind hp hX hy he (by simp) hs with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp at h
        exact .inl h.1
      · rw [TraceCorr.role_corr hc] at hq
        rcases (TraceCorr.bar_info hp hX hq he).2 with ⟨rfl, -⟩ | ⟨kk, rfl, -⟩
        · exact .inr (.inl rfl)
        · rcases TraceCorr.fin2 kk with rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
    have := bar_split (by simp [barStart, barTmem]) (by simp only [barStart, statId]; omega)
      (by simp only [barStart, statId]; omega) (by simp only [barTmem, statId]; omega)
      (by simp only [barTmem, statId]; omega) (by simp only [statId]; omega) hid
    omega

/-- At a correction state with an event the lane has made the startup's barrier once. -/
theorem corr_bar0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {y : Nat} (hc : IsCorr L y)
    {k : Nat} {e : Event} (he : X.get (y, k) = some e) {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.correction, d⟩))) :
    bars X y k barStart = 1 := by
  have hle : ∀ n ≤ (X.tr y).length, bars X y n barStart ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; simp [bars, pre]
    | succ n ih =>
      intro hn
      obtain ⟨f, hf⟩ := Thread.get_of_lt (X := X) (g := y) (k := n) (by omega)
      simp only [bars, pre] at ih ⊢
      rw [Thread.countP_succ hf]
      by_cases hb : isBarId barStart f = true
      · obtain ⟨pc, kd⟩ := f
        cases kd <;> simp [Execution.isBarId] at hb
        rename_i id cnt md
        subst hb
        rcases Thread.start_or_role hp hX ht hf (by simp) with hs | hq
        · have h0 := (TraceStart.start_bar_first hp hX hf (by simp [isBarEv]) hs).2
          have hm : ((X.tr y).take n).countP (isBarId barStart) ≤
              ((X.tr y).take n).countP isBarEv := by
            apply List.countP_mono_left
            intro x _ hx
            obtain ⟨pcx, kx⟩ := x
            cases kx <;> simp_all [Execution.isBarId, isBarEv]
          simp only [pre] at h0
          simp only [isBarId_bar, ite_true]; omega
        · rw [TraceCorr.role_corr hc] at hq
          rcases (TraceCorr.bar_info hp hX hq hf).2 with ⟨h, -⟩ | ⟨kk, h, -⟩ <;>
            simp [barStart, statId] at h
          omega
      · simp only [hb, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih (by omega)
  have hkl : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨j, hj, pc, hjb⟩ := Thread.bar0_before hp hX he hσ
  have hc1 := Thread.countP_succ (X := X) hjb (isBarId barStart)
  have hm := Thread.countP_mono (X := X) (g := y) (isBarId barStart)
    (show j + 1 ≤ k by omega)
  have h3 := hle k hkl.le
  simp only [bars, pre] at h3 ⊢
  simp only [isBarId_bar, ite_true] at hc1
  omega

end CorrBars

section CorrRound
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- **The rescale round of a correction state is one of the tile's**: a state in rescale round `r`
(the ledger's round) has `r + 2 ≤ t.n`. -/
theorem corr_round (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads) (hc : IsCorr L y)
    {k : Nat} {e : Event} (he : X.get (y, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.correction, d⟩)))
    {r : Nat} (hR : ∀ o, (pre X y k).countP (o.f L y) = TraceCorr.cnt d.site r o)
    {st kk : Fin 2} (hs : d.site = .rarr st kk ∨ (∃ c, d.site = .rld st c) ∨
      ∃ c, d.site = .rst st c)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L y) = some t) : r + 2 ≤ t.n := by
  have hr : Role.ofWarp (Thread.warp L y) = .correction := TraceCorr.role_corr hc
  obtain ⟨hF, -⟩ := cfits_at (pr := pr) hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords' hp hX g k pc b bs hb he) hSc hy hr hσ
    (hrb k) he hub
  obtain ⟨rS, nv', -, hSide, -, hnb⟩ := hF
  have hround : IsRound d.site = true := by
    rcases hs with hs | ⟨c, hs⟩ | ⟨c, hs⟩ <;> rw [hs] <;> rfl
  simp only [Side, hround, ite_true] at hSide
  obtain ⟨-, hlt, hr2, -⟩ := hSide
  have hkl : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  have hb := corr_bcnt hp hX ht hy hc k hkl.le
  have h0 := corr_bar0 hp hX ht hc he hσ
  have e2 : bars X y k barTmem = TraceCorr.cnt d.site r .b2 := hR .b2
  have e3 : bars X y k (statId 0 (warp L y - 8)) = TraceCorr.cnt d.site r (.sb 0) := hR (.sb 0)
  have e4 : bars X y k (statId 1 (warp L y - 8)) = TraceCorr.cnt d.site r (.sb 1) := hR (.sb 1)
  have hN := corr_rounds hp hy hT
  have hnR : nR p L y = (refBlocks p L y).toNat - 1 := by simp [nR, hlt]
  rcases hs with hs | ⟨c, hs⟩ | ⟨c, hs⟩ <;> rw [hs] at hnb e2 e3 e4 <;>
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
    simp [TraceCorr.cnt, TraceCorr.vec, baseB] at hnb e2 e3 e4 <;> omega

end CorrRound

section SyncFinal
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- **A correction lane's P-full arrivals before its O-full poll of the stage are the tile's
start and rescale rounds**: fewer than `t.n`. -/
theorem corr_arr_lt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads) (hc : IsCorr L y)
    {k : Nat} {e : Event} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (he : X.get (y, k) = some e) (hk : e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc)
    (hno : polls L X y k (.oFull st) = 0)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L y) = some t) :
    arrs L X y k (.pFull st) + 1 ≤ t.n := by
  have hq := TraceCorr.inrole_arrive hp hX ht hc he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ, hev, -, -, r, hR⟩ := TraceCorr.at_role hp hX hq he hub
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  obtain ⟨-, -, -, -, hl, hs⟩ := TraceCorr.arrive_site hev
  have hoff := TraceCorr.bl_eq hl.symm
  have ha : arrs L X y k (.pFull st) = TraceCorr.cnt d.site r (.pF st) := hR (.pF st)
  have ho : polls L X y k (.oFull st) = TraceCorr.cnt d.site r (.oF st) := hR (.oF st)
  have h1 : 1 ≤ t.n := (Thread.tileOk hp hT).2.blocks
  rw [ha]; rw [ho] at hno
  rcases hs with ⟨kk, hs⟩ | hs | ⟨s1, kk, hs⟩ | hs | ⟨s1, hs⟩ | ⟨s1, kk, hs⟩
  · rw [hs] at hoff ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec] <;> omega
  · rw [hs] at hoff ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Correction.arrOff, Mb.off] at hoff
  · have hr2 := corr_round hp hX ht hSc hrb hy hc he hub hσ hR (kk := kk) (.inl hs) hT
    rw [hs] at hoff hno ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec] <;> omega
  · rw [hs] at hoff
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Correction.arrOff, Mb.off] at hoff
  · rw [hs] at hoff
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff
  · rw [hs] at hoff hno ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec] at hno ⊢

end SyncFinal

section SyncFinal2
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- A softmax lane's statistics-barrier event is a round's arrival or the final one. -/
theorem soft_stat_site {h : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L h d e) {id : Nat} {cnt : Option Nat} {md : BarMode}
    (hk : e.kind = .bar id cnt md) (hid : 3 ≤ id ∧ id ≤ 10) :
    (∃ r, d.site = .narr r) ∨ d.site = .finarr := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff,
    Softmax.rdOrUb, Softmax.tcLdOrUb] at hE <;> (try split at hE) <;>
    simp_all

end SyncFinal2

section SyncFinal3
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- A softmax lane's statistics arrival of ordinal `N`: a round's (`N + 1` S-full polls) or the
final one (`N = t.n`). -/
theorem soft_stat (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S) {h : Nat}
    (hrb : ∀ k, RecvBefore L X S h k) (hh : h < L.threads) (hw : warp L h < 8)
    {i pc : Nat} {cnt : Option Nat} {md : BarMode}
    (hi : X.get (h, i) = some ⟨pc, .bar (statId (softStage L h) (warp L h % 4)) cnt md⟩) :
    polls L X h i (.sFull (sfOf L h)) =
        bars X h i (statId (softStage L h) (warp L h % 4)) + 1 ∨
      ∃ t, Thread.tileMap p L (cta L h) = some t ∧
        bars X h i (statId (softStage L h) (warp L h % 4)) = t.n := by
  have hid : 3 ≤ statId (softStage L h) (warp L h % 4) ∧
      statId (softStage L h) (warp L h % 4) ≤ 10 := by
    unfold statId softStage; omega
  have hub : ∀ f, (Event.mk pc (.bar (statId (softStage L h) (warp L h % 4)) cnt md)).kind ≠
      .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw hi hub (by simp; omega)
  obtain ⟨hE, -⟩ := ev_at hp hX hh hi hub hσ
  have hL := led_at hp hX hh hw hσ hi
  rw [← ct_S hw, ← ct_N hw]
  rcases soft_stat_site hE rfl hid with ⟨r, hs⟩ | hs
  · left
    simp only [Led, hs] at hL
    obtain ⟨u, hR, -⟩ := hL
    have := hR.1; have := hR.2.2.1
    omega
  · right
    have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨t, hT⟩ := soft_tile hp hX hS hrb hh hw hil hσ (by rw [hs]; trivial)
    have hF := fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hrb hh hw hT
      hil.le hσ (noUb_of hX hi) (by rw [hs]; trivial)
    exact ⟨t, hT, by have := hF.2.2.2.1; omega⟩

/-- **`CorrFacts.sync_not_final`**: a correction lane's P-full arrival made before its O-full poll
of the stage (start or rescale round, ordinal `< t.n`) meets a softmax statistics arrival of a
round, not the final one (ordinal `t.n`). -/
theorem sync_not_final (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {y k e h i pc cnt md} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc →
      (∀ j < k, ∀ pc' par acq sc', ¬ At X y j ⟨pc', .wait ((Mb.oFull st).loc L (cta L y)) par true
        acq sc'⟩) →
      h < L.threads → IsSoft L h → cta L h = cta L y → warp L h = warp L y - 8 + 4 * st.val →
      At X h i ⟨pc, .bar (statId st.val (warp L y - 8)) cnt md⟩ →
      bars X h i (statId st.val (warp L y - 8)) = arrs L X y k (.pFull st) →
      polls L X h i (.sFull st) ≠ bars X h i (statId st.val (warp L y - 8)) := by
  intro y k e h i pc cnt md st tx c rel sc hy hcy he hk hnp hh hsh hch hwh hi hbi
  have hw : warp L h < 8 := hsh
  have h8 := hcy.1; have h12 := hcy.2
  have hst : statId st.val (warp L y - 8) = statId (softStage L h) (warp L h % 4) := by
    unfold softStage; congr 1 <;> omega
  have hsf : st = sfOf L h := by
    apply Fin.ext; show st.val = softStage L h % 2; unfold softStage; omega
  rw [hst] at hi hbi ⊢
  rw [hsf]
  rcases soft_stat hp hX ht hS (hrb h hh) hh hw hi with h1 | ⟨t, hT, hN⟩
  · omega
  · -- the final arrival: ordinal `t.n`, while the correction lane's arrival is a round's
    have hno : polls L X y k (.oFull st) = 0 := by
      by_contra hpos
      obtain ⟨j, hj, -, ej, hej, hfj⟩ := TraceCorr.nth_event (X := X) (n := 0)
        (okPoll ((Mb.oFull st).loc L (cta L y))) (Nat.pos_of_ne_zero hpos)
      obtain ⟨pcj, kj⟩ := ej
      cases kj <;> simp only [okPoll, sourceWaitSuccess, reduceCtorEq] at hfj
      rename_i m' par ok acq sc'
      cases ok
      · cases hfj
      · simp only [decide_eq_true_eq] at hfj
        subst hfj
        exact hnp j hj pcj par acq sc' hej
    rw [hch] at hT
    have := corr_arr_lt hp hX ht hSc (hrb y hy) hy hcy he hk hno hT
    intro _
    omega

end SyncFinal3

section OAccess
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr
open PTX.Kernels.TmlFa4Fwd.Proof.TraceCorrSite (rldAddr fldAddr)
variable {S : CollSched L} {pr : Nat → Nat → Bool}

/-- A correction lane's Tensor Memory access: a rescale load or store, or a final load. -/
theorem corr_access (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {h i a : Nat} {vals : List Value}
    (hc : IsCorr L h) (hacc : X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) :
    ∃ e d, X.get (h, i) = some e ∧
      Frame.stateAt (Thread.ctl p L) X h i = some (some (.inr ⟨.correction, d⟩)) ∧
      TraceCorr.Ledger L X h d i ∧ (∀ f, e.kind ≠ .ub f) ∧
      ((∃ st c, (d.site = .rld st c ∨ d.site = .rst st c) ∧ a = rldAddr h st c ∧
          vals.length = 16) ∨
        (∃ st j, d.site = .fld st j ∧ a = fldAddr h st j ∧ vals.length = 8)) := by
  rcases hacc with ⟨pc, he⟩ | ⟨pc, he⟩
  · obtain ⟨d, hσ, hL, -, hs⟩ := TraceCorr.tld_info hp hX
      (TraceCorr.inrole_tc hp hX ht hc he) he
    have hub : ∀ f, (Event.mk pc (.tc (.ld a vals .s32x32b))).kind ≠ .ub f := by
      intro f h; cases h
    refine ⟨_, d, he, hσ, hL, hub, ?_⟩
    rcases hs with ⟨st, c, h1, h2, h3⟩ | ⟨st, j, h1, h2, h3⟩
    · exact .inl ⟨st, c, .inl h1, h2, h3⟩
    · exact .inr ⟨st, j, h1, h2, h3⟩
  · obtain ⟨d, hσ, hL, -, st, c, h1, h2, h3⟩ := TraceCorr.tst_info hp hX
      (TraceCorr.inrole_tc hp hX ht hc he) he
    have hub : ∀ f, (Event.mk pc (.tc (.st a vals .s32x32b))).kind ≠ .ub f := by
      intro f h; cases h
    exact ⟨_, d, he, hσ, hL, hub, Or.inl ⟨st, c, Or.inr h1, h2, h3⟩⟩

/-- **`CorrFacts.o_access`**: an accumulator access of a rescale round follows the stage's
statistics sync of its P-full count, whose softmax partner arrival is a round's (the round is
one of the tile's); a final access follows an O-full poll. -/
theorem o_access (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hS : SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {h i a st} {vals : List Value}, h < L.threads → 8 ≤ warp L h → warp L h < 12 →
      (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
      (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) →
      (∃ j < i, ∃ pc, At X h j ⟨pc, .bar (statId st (warp L h - 8)) (some 64) .sync⟩ ∧
        bars X h j (statId st (warp L h - 8)) = Tm.pArr L X h st i ∧
        ∀ {g e pc' cnt md}, g < L.threads → cta L g = cta L h →
          warp L g = warp L h - 8 + 4 * st →
          At X g e ⟨pc', .bar (statId st (warp L h - 8)) cnt md⟩ →
          bars X g e (statId st (warp L h - 8)) = Tm.pArr L X h st i →
          Tm.sPolls L X g st e = Tm.pArr L X h st i + 1) ∨
      ∃ j < i, ∃ pc par acq sc, At X h j ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩ := by
  intro h i a st vals hh h8 h12 hacc hin
  have hc : IsCorr L h := ⟨h8, h12⟩
  obtain ⟨e, d, he, hσ, ⟨-, r, hR⟩, hub, hs⟩ := corr_access hp hX ht hc hacc
  rcases hs with ⟨st', c, hs, rfl, hl⟩ | ⟨st', j, hs, rfl, hl⟩
  · -- a rescale access: the round's statistics sync
    have hst : st = st'.val := by
      have := hin 0 (by omega)
      rw [TraceCorrSite.cell_rld hp] at this
      simp only [Tm.InO] at this
      have := st'.isLt; have := c.isLt; omega
    subst hst
    have ha : Tm.pArr L X h st'.val i = TraceCorr.cnt d.site r (.pF st') := hR (.pF st')
    have hb : bars X h i (statId st'.val (warp L h - 8)) = TraceCorr.cnt d.site r (.sb st') :=
      hR (.sb st')
    have hlt : Tm.pArr L X h st'.val i < bars X h i (statId st'.val (warp L h - 8)) ∧
        Tm.pArr L X h st'.val i = r + 1 := by
      rw [ha, hb]
      rcases hs with hs | hs <;> rw [hs] <;>
        rcases TraceCorr.fin2 st' with rfl | rfl <;> simp [TraceCorr.cnt, TraceCorr.vec] <;> omega
    left
    obtain ⟨j, hj, hcj, ej, hej, hfj⟩ := TraceCorr.nth_event (X := X)
      (Execution.isBarId (statId st'.val (warp L h - 8))) hlt.1
    obtain ⟨pcj, kj⟩ := ej
    have hb' : ∃ c' md', kj = .bar (statId st'.val (warp L h - 8)) c' md' := by
      cases kj <;> simp [Execution.isBarId] at hfj
      exact ⟨_, _, by rw [hfj]⟩
    obtain ⟨c', md', rfl⟩ := hb'
    have hqj := TraceCorr.inrole_bar hp hX ht hc hej (by unfold barStart statId; omega)
    obtain ⟨-, ⟨h2, -⟩ | ⟨kk, h2, rfl, rfl⟩⟩ := TraceCorr.bar_info hp hX hqj hej
    · unfold statId at h2; omega
    refine ⟨j, hj, pcj, hej, hcj, ?_⟩
    intro g ev pc' cnt md hg hcg hwg hev hbe
    have hw : warp L g < 8 := by have := st'.isLt; omega
    have hid : statId st'.val (warp L h - 8) = statId (softStage L g) (warp L g % 4) := by
      unfold softStage; congr 1 <;> omega
    rw [hid] at hev hbe
    have hsg : warp L g / 4 = st'.val := by have := st'.isLt; omega
    rcases soft_stat hp hX ht hS (hrb g hg) hg hw hev with h1 | ⟨t, hT, hN⟩
    · have e1 := sPolls_eq (X := X) hw ev
      rw [hsg] at e1
      rw [e1]; omega
    · exfalso
      rw [hcg] at hT
      have := corr_round hp hX ht hSc (hrb h hh) hh hc he hub hσ hR (kk := 0)
        (by rcases hs with hs | hs <;> [exact .inr (.inl ⟨c, hs⟩); exact .inr (.inr ⟨c, hs⟩)]) hT
      omega
  · -- a final load: after the O-full poll
    have hst : st = st'.val := by
      have := hin 0 (by omega)
      rw [TraceCorrSite.cell_fld hp] at this
      simp only [Tm.InO] at this
      have := st'.isLt; have := j.isLt; omega
    subst hst
    right
    have ho : polls L X h i (.oFull st') = TraceCorr.cnt d.site r (.oF st') := hR (.oF st')
    have hpos : 0 < polls L X h i (.oFull st') := by
      rw [ho, hs]
      rcases TraceCorr.fin2 st' with rfl | rfl <;> simp [TraceCorr.cnt, TraceCorr.vec]
    obtain ⟨j', hj', -, ej, hej, hfj⟩ := TraceCorr.nth_event (X := X) (n := 0)
      (okPoll ((Mb.oFull st').loc L (cta L h))) hpos
    obtain ⟨pcj, kj⟩ := ej
    cases kj <;> simp only [okPoll, sourceWaitSuccess, reduceCtorEq] at hfj
    rename_i m' par ok acq sc'
    cases ok
    · cases hfj
    · simp only [decide_eq_true_eq] at hfj
      subst hfj
      exact ⟨j', hj', pcj, par, acq, sc', hej⟩

end OAccess

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceCross

/-! ## The bundles -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The softmax lanes' facts** under the collective schedule `S` (the softmax and correction
warps' shares, `RecvBefore` for every thread), given `exit_bias` (the loader warp's Bias rounds
against the tile, not proved here). -/
theorem softFacts_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hS : SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hbias : ∀ {g k pc y}, g < L.threads → IsSoft L g → lane L g = 0 →
      At X g k ⟨pc, .exit⟩ → y < L.threads → warp L y = 14 → cta L y = cta L g →
      arrs L X y (X.tr y).length (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ≤
        polls L X g k (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩)) :
    Frame.Tracked (Thread.ctl p L) X → RingFacts L X → SoftFacts L X := fun ht hring =>
  softFacts_of p hp hX ht hring (TraceCross.lock_bias hp hX ht hring hS hrb) hbias
    (TraceCross.exit_stat hp hX ht hS hSc hrb)

end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The correction lanes' facts** under the collective schedule `S` (the softmax, correction
and MMA warps' shares, `RecvBefore` for every thread), given `o_final` (the MMA lanes' P-full
polls against the tile, not proved here). -/
theorem corrFacts_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hS : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (hof : ∀ {y k e g i f h} {sp : TcCommit.Spec} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc → g < L.threads →
      cta L g = cta L y → At X g i f → f.kind = .tc (.commit sp) →
      sp.mbar = (Mb.oFull st).loc L (cta L g) → h < L.threads → cta L h = cta L y → IsMma L h →
      arrs L X y k (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st)) :
    Frame.Tracked (Thread.ctl p L) X → RingFacts L X → CorrFacts L X := fun ht hring =>
  corrFacts hp hX ht hring (TraceCross.corr_end hp hX ht hSm hSc hrb)
    (TraceCross.sync_not_final hp hX ht hS hSc hrb) hof (TraceCross.o_access hp hX ht hS hSc hrb)

end PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
