-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Pv
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Output
import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
import Lemmas.Hw.Tcgen05.TcDataCell
import Lemmas.Hw.Tcgen05.TcFence

public section

/-! # The final values of the output accumulator

A correction load of credit `q` returns the accumulator after tile `q - 1` (`corr_load`). A rescale
store of tile `u + 1` is the loaded accumulator times the factor of the round, which the correction
lane read from its row's softmax lane (`Values/Stats.lean`); a round without a store has the factor
one (`CorrValues.skip`, `Math.factor_one`). So the accumulator follows the online recursion of the
row's factors (`before_eq`), and a final staging write is the row's attention (`finalVals`, with
`Values/Final.lean`'s `row_final`).

The commit that a correction load follows comes from its Tensor Memory route
(`corrCommit_of`). The statistics hand-off supplies `FactorReads` and `SumReads`
(`Values/Stats.lean`).

Ported from the old `Protocol/Values/{PvChain,CorrLink,CorrVals}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX TcMma PTX.Numeric.OnlineFold
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX.Kernels.TmlFa4Fwd.Proof.Tm (Qk Pv sCommits sPolls pPolls pArr qkDsc pvDsc InO InP InS)

noncomputable section

/-- For a correction load of a stage's accumulator, the MMA lane of the CTA has made a commit
after at least as many P-full polls of the stage as the load's credit. -/
@[expose] def CorrCommit (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) → ∃ y k s, X.Commit (y, k) s ∧ y / L.block = h / L.block ∧
      warp L y = 12 ∧ pArr L X h st i ≤ pPolls L X y st k

/-- Rescale loads follow the S-full commit of their round. Final loads follow the O-full commit,
which comes after the MMA that supplies the loaded cell. -/
theorem corrCommit_of {L : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : TcThread L X)
    (hf : ThreadFacts L X) (hH : TcHandoffs L X) : CorrCommit L X := by
  intro h i a j st vals hh h8 h12 hld hj hO
  obtain ⟨s, hs, hcells, -, -⟩ := ht.corr_ld hh h8 h12 hld
  have eq : s = st := by
    have h := hcells j hj
    unfold InO at h hO
    omega
  subst s
  rcases hH.route hh h8 h12 (.inl hld) hcells with
    ⟨g, e, pc, p, acq, sc, hg, hgc, hgw, hst, hwait, hcnt, -⟩ |
    ⟨e, pc, p, acq, sc, -, hwait, -⟩
  · rw [← hst] at hwait
    obtain ⟨⟨y, k⟩, sp, -, -, ⟨pcy, hy⟩, hyc, hmb, hsCount, -⟩ := hH.s hg hgw hwait
    rw [hst] at hmb hsCount
    have hyl := V5.Frame.lt_of_get hX hy
    obtain ⟨-, -, -, hyw, -⟩ := RingsTmem.commit_info hf hyl hy rfl
    obtain ⟨e', he'k, pc', inst, ld, he', hr⟩ :=
      hf.mma.s_route (st := ⟨st, hs⟩) hyl hy rfl hmb
    have hpoll := (hr y e' pc' inst ld hyl rfl hyw he' rfl).1
    refine ⟨y, k, sp, ⟨pcy, hy⟩, hyc.trans hgc, hyw, ?_⟩
    exact (hcnt.symm.trans hsCount.symm).le.trans
      (hpoll.trans (pPolls_mono he'k.le))
  · obtain ⟨⟨y, k⟩, sp, -, -, ⟨pcy, hy⟩, hyc, hmb, -⟩ := hH.o hh h8 h12 hs hwait
    have hyl := V5.Frame.lt_of_get hX hy
    obtain ⟨-, -, -, hyw, -⟩ := RingsTmem.commit_info hf hyl hy rfl
    obtain ⟨⟨z, f⟩, hmma, hcell, hpoll⟩ := ht.corr_cover hh h8 h12 hld hj hO
    have hzc : cta L z = cta L h := mma_lead ht hmma hcell
    obtain ⟨d, s, acc, mask, pcz, hz⟩ := hmma
    obtain ⟨hzy, hfk⟩ := hf.mma.o_last (st := ⟨st, hs⟩) hyl hy rfl hmb
      (V5.Frame.lt_of_get hX hz) (hzc.trans hyc.symm) hz rfl
    subst z
    exact ⟨y, k, sp, ⟨pcy, hy⟩, hyc, hyw, hpoll.ge.trans (pPolls_mono hfk.le)⟩

/-- **A correction lane's factor reads return its row's factors** (`Values/Stats.lean`): a read of
word 0 after `u + 1` syncs, `1 ≤ u < t.n`, is the factor of round `u` of the row's softmax lane,
and only that number. -/
@[expose] def FactorReads (L : Launch) (X : Execution) (T : TileMap) (D : Nat → RowData) :
    Prop :=
  ∀ {g i ra st u : Nat} {bs : List (Option Byte)} {t : Tile}, g < L.threads → IsCorr L g →
    st < 2 → T (cta L g) = some t → At X g i ⟨ra, statRd L g st 0 bs⟩ →
    bars X g i (statId st (warp L g - 8)) = u + 1 → 1 ≤ u → u < t.n →
    ReadsScale bs ((D (softLane L (cta L g) st (row L g))).f u) ∧
      ∀ f, ReadsScale bs f → f = (D (softLane L (cta L g) st (row L g))).f u

/-- **A correction lane's row-sum read returns its row's sum** (`Values/Stats.lean`): a read of
word 0 after `t.n + 1` syncs. -/
@[expose] def SumReads (L : Launch) (X : Execution) (T : TileMap) (D : Nat → RowData) : Prop :=
  ∀ {g i ra st : Nat} {bs : List (Option Byte)} {rs : ℝ} {t : Tile}, g < L.threads →
    IsCorr L g → st < 2 → T (cta L g) = some t → At X g i ⟨ra, statRd L g st 0 bs⟩ →
    bars X g i (statId st (warp L g - 8)) = t.n + 1 → ReadsF32 bs rs →
    rs = (D (softLane L (cta L g) st (row L g))).rs

/-- The correction lane of row `ρ` of CTA `c`. -/
@[expose] def corrLane (L : Launch) (c ρ : Nat) : Nat := c * L.block + 256 + ρ

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap} {D : Nat → RowData}
  {I : Nat → Inputs}

theorem corrLane_spec (hp : Pre p L m) {c ρ : Nat} (hc : c < L.grid) (hρ : ρ < 128) :
    corrLane L c ρ < L.threads ∧ IsCorr L (corrLane L c ρ) ∧ cta L (corrLane L c ρ) = c ∧
      row L (corrLane L c ρ) = ρ := by
  have hb := hp.block
  unfold corrLane IsCorr warp cta row Launch.threads
  rw [hb]
  have := Nat.mul_le_mul_right 512 (show c + 1 ≤ L.grid by omega)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- The P-full arrivals in the interface's counter. -/
theorem arrs_pFull {g k st : Nat} (hst : st < 2) :
    arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = pArr L X g st k := by
  simp only [arrs, pArr, pre, Mb.loc, Mb.off, Nat.mod_eq_of_lt hst, cta]

/-- The O-full polls in the interface's counter. -/
theorem polls_oFull {g k st : Nat} (hst : st < 2) :
    polls L X g k (.oFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) =
      V5.okPolls (Tm.oFull L (g / L.block) st) ((X.tr g).take k) := by
  simp only [polls, pre, Mb.loc, Mb.off, Nat.mod_eq_of_lt hst, cta]

private theorem xor_lt8 : ∀ a < 8, ∀ b < 8, a ^^^ b < 8 := by decide

private theorem xor_cancel8 : ∀ a < 8, ∀ b < 8, ∀ c < 8, a ^^^ c = b ^^^ c → a = b := by decide

/-- A staging word is of one stage and one column. -/
theorem stageLoc_inj {c c' st st' ρ d d' : Nat} (hst : st < 2) (hst' : st' < 2) (hd : d < 128)
    (hd' : d' < 128) (h : stageLoc L c st ρ d 0 = stageLoc L c' st' ρ d' 0) :
    st = st' ∧ d = d' := by
  simp only [stageLoc, Loc.mk.injEq, Sh.base, Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hst',
    true_and] at h
  have h1 := xor_lt8 (d % 32 / 4) (by omega) (ρ % 8) (Nat.mod_lt _ (by decide))
  have h2 := xor_lt8 (d' % 32 / 4) (by omega) (ρ % 8) (Nat.mod_lt _ (by decide))
  have e1 : st = st' := by omega
  have e2 : d / 32 = d' / 32 := by omega
  have e3 : d % 32 / 4 ^^^ ρ % 8 = d' % 32 / 4 ^^^ ρ % 8 := by omega
  have e4 := xor_cancel8 _ (by omega) _ (by omega) _ (Nat.mod_lt _ (by decide)) e3
  exact ⟨e1, by omega⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
  (hI : OperandVals L X I) (htf : ThreadFacts L X) (hsoft : SoftLink p L X T D)
  (hx : CorrCommit L X)
include hp hX ht hH hlive hI htf hsoft hx

omit hX ht hH hlive hI htf hsoft hx in
/-- A cell of a correction thread's `.32x32b` access. -/
theorem corr_cell {h a j : Nat} : (tcDataCell32 L h a j).lane = row L h ∧
    (tcDataCell32 L h a j).cta = h / L.block :=
  ⟨cell_row hp h a j, rfl⟩

/-- **A correction load of credit `q` returns the accumulator after tile `q - 1`.** -/
theorem corr_load {h i a j st : Nat} {vals : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ warp L h) (h12 : warp L h < 12) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    (hcb : CorrBelow L X st (tcDataCell32 L h a j) (pArr L X h st i - 1)) :
    vals[j]? = some (.float .f32 (acc L X
      (D (softLane L (h / L.block) st (tcDataCell32 L h a j).lane)).P (I (h / L.block)) st
      (tcDataCell32 L h a j) ((tcDataCell32 L h a j).column - (256 + 128 * st))
      (pArr L X h st i - 1))) := by
  have hR : OReady L X := oready ht hH
  obtain ⟨st', hst', hcells, -, h1⟩ := ht.corr_ld hh h8 h12 hld
  have hst2 : st' = st := by
    have := hcells j hj; unfold InO at this hO; omega
  subst hst2
  have hst := hst'
  obtain ⟨y, K, s, hcom, hcy, hyw, hle⟩ := hx hh h8 h12 hld hj hO
  obtain ⟨pcK, heK⟩ := id hcom
  obtain ⟨k, hkK, hq⟩ := pv_step_before htf hyw hst heK (.inr ⟨_, rfl⟩)
    (v := pArr L X h st' i - 1) (by omega) (fun j' h' => by
      obtain ⟨_, _, e⟩ := h'.issue
      rw [heK] at e
      cases e) 7 7 rfl
  obtain ⟨hl, hcta⟩ := corr_cell (L := L) hp (h := h) (a := a) (j := j)
  have hlr : (tcDataCell32 L h a j).lane < 128 := by rw [hl]; unfold row; omega
  have hcolb : 256 + 128 * st' ≤ (tcDataCell32 L h a j).column ∧
      (tcDataCell32 L h a j).column < 384 + 128 * st' := hO
  obtain ⟨pcq, dbq, heq⟩ := id hq.issue
  have hceq : (⟨y / L.block, (tcDataCell32 L h a j).lane, 256 + 128 * st' +
      ((tcDataCell32 L h a j).column - (256 + 128 * st'))⟩ : Cell) = tcDataCell32 L h a j := by
    have : 256 + 128 * st' + ((tcDataCell32 L h a j).column - (256 + 128 * st')) =
        (tcDataCell32 L h a j).column := by omega
    rw [this, hcy, ← hcta]
  have hc : X.MmaCell (y, k) (tcDataCell32 L h a j) := by
    refine ⟨_, _, _, _, (tcDataCell32 L h a j).lane,
      (tcDataCell32 L h a j).column - (256 + 128 * st'), ⟨pcq, heq⟩, ?_⟩
    rw [pv_pos hst dbq hlr (by omega), hceq]
  have hm : MmaEv X (y, k) := ⟨_, _, _, _, _, heq⟩
  have hqp := hq.p
  have hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      pPolls L X x.1 st' x.2 ≤ pPolls L X y st' k → x = (y, k) ∨ x.2 < k := by
    rintro ⟨g', k'⟩ hx' hcx hle'
    obtain ⟨hg', u', j', hq'⟩ := pv_of_writer hX ht htf hm hc hO hx' hcx
    simp only at hg' hq' hle'
    subst hg'
    rcases Nat.lt_trichotomy k' k with hk | rfl | hk
    · exact .inr hk
    · exact .inl rfl
    · exfalso
      have m1 := pPolls_mono (L := L) (X := X) (g := g') (st := st') hk.le
      have hp' := hq'.p
      obtain rfl : u' = pArr L X h st' i - 1 := by omega
      have := htf.mma.pv_order hq hq' hk
      have := j'.isLt
      omega
  have hdone : DoneBefore L X (y, k) (h, i) :=
    hR hh h8 h12 (.inl hld) hcells hm ⟨_, hc, hO⟩ hcy (by simp only; omega)
  have hrs := o_readSource hp ht hH.p hR hh h8 h12 hld hj hO hm hc (by simp only; omega) hlast
    (fun cta r hr hcov rel hrel => .inl (hlive (.inr (.inl ⟨j, loadCell32 hld hj⟩)) cta r hr hcov
      rel hrel))
  have hres := pv_result hp hX ht hH hlive hI htf hsoft (row := (tcDataCell32 L h a j).lane)
    (col := (tcDataCell32 L h a j).column - (256 + 128 * st')) hst hlr (by omega) _ 7
    (by rw [hceq]; exact hcb) rfl hq (hdone.done hX.tcCommit)
  rw [hceq, hcy] at hres
  obtain ⟨word, hword, hcw⟩ :=
    hX.tcRead.1 _ a vals _ j _ _ _ hld (loadCell32 hld hj) hrs (.inl hres)
  rw [hword]
  rcases hcw with ⟨-, rfl⟩ | ⟨hb, -⟩
  · rfl
  · simp [Value.bytes, FloatFmt.bytes] at hb

end

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
  (hI : OperandVals L X I) (htf : ThreadFacts L X) (hv : ValueFacts p L X T D)
  (hx : CorrCommit L X) (hfac : FactorReads L X T D) (hsum : SumReads L X T D)
include hp hX ht hH hlive hI htf hv hx hfac hsum

omit hsum in
/-- **The accumulator before a later tile** is the one after the tile before, rescaled by the
row's factor: by the correction lane's rescale store, or, without one, the factor is one. -/
theorem before_eq {c : Nat} {t : Tile} (hc : T c = some t) (hcg : c < L.grid) {st ρ d u : Nat}
    (hst : st < 2) (hρ : ρ < 128) (hd : d < 128) (hu : u + 1 < t.n)
    (hrd : ∃ i ra bs, At X (corrLane L c ρ) i ⟨ra, statRd L (corrLane L c ρ) st 0 bs⟩ ∧
      bars X (corrLane L c ρ) i (statId st (warp L (corrLane L c ρ) - 8)) = u + 1 + 1)
    (hcont : ∃ k', u + 1 + 1 ≤ Tm.pArr L X (corrLane L c ρ) st k')
    (hle : (D (softLane L c st ρ)).f (u + 1) ≤ 1) :
    before L X (D (softLane L c st ρ)).P (I c) st ⟨c, ρ, 256 + 128 * st + d⟩ d (u + 1) =
      acc L X (D (softLane L c st ρ)).P (I c) st ⟨c, ρ, 256 + 128 * st + d⟩ d u *
        (D (softLane L c st ρ)).f (u + 1) := by
  obtain ⟨hgl, hgc, hgcta, hgrow⟩ := corrLane_spec hp hcg hρ
  have hO : InO st (⟨c, ρ, 256 + 128 * st + d⟩ : Cell) :=
    ⟨by simp only; omega, by simp only; omega⟩
  by_cases hex : ∃ y, CorrStored L X st ⟨c, ρ, 256 + 128 * st + d⟩ (u + 1) y
  · obtain ⟨y, hy⟩ := hex
    rw [before_stored hy (fun y' hy' => corrStored_unique hp ht hO hy' hy)]
    obtain ⟨g', k, a, j, vals, hs, hj, hceq, hpa, hval⟩ := hy
    obtain ⟨hg'l, hg'w⟩ := ht.tc_role (.inr hs)
    have h8 : 8 ≤ warp L g' := by
      by_contra h8
      have hP' := (ht.soft_st hg'l (by omega) hs).1 j hj
      rw [hceq] at hP'
      unfold InP at hP'
      unfold InO at hO
      omega
    obtain ⟨k', a', vals', x, i, ra, bs, f, st0, hk', hld, hcc, hx', hik, hrdi, hf, hvals, hst0,
      hO0, hbars, hpa'⟩ := hv.corr.rescale_ld hg'l ⟨h8, hg'w⟩ hs hj
    have hst0e : st0 = st := by
      rw [hceq] at hO0; unfold InO at hO0 hO; simp only at hO0 hO; omega
    subst hst0e
    have hgc' : g' / L.block = c := congrArg Cell.cta hceq
    have hgr' : row L g' = c * 0 + ρ := by
      rw [← cell_row hp g' a j]; simp only [Nat.mul_zero, Nat.zero_add]
      exact congrArg Cell.lane hceq
    simp only [Nat.mul_zero, Nat.zero_add] at hgr'
    have hj' : j < vals'.length := (List.getElem?_eq_some_iff.mp hx').1
    have hload := corr_load hp hX ht hH hlive hI htf hv.soft hx hg'l h8 hg'w hld hj'
      (by rw [hcc]; exact hO0) (corrBelow_of ht (corr_f32 hv) (by rw [hcc]; exact hO0))
    rw [hcc, hceq, hpa', hpa, hx', hgc'] at hload
    simp only [Option.some.injEq, Value.float.injEq, true_and, Nat.add_sub_cancel,
      Nat.add_sub_cancel_left] at hload
    have hTc : T (cta L g') = some t := by unfold cta; rw [hgc']; exact hc
    have hff := (hfac hg'l ⟨h8, hg'w⟩ hst0 hTc hrdi (by rw [hbars, hpa]) (by omega)
      (by omega)).2 f hf
    have hcg' : cta L g' = c := hgc'
    rw [hcg', hgr'] at hff
    rw [hvals, Option.some.injEq, Value.float.injEq] at hval
    rw [← hval.2, hload, hff]
  · rw [before_skip hex]
    obtain ⟨i, ra, bs, hAt, hb⟩ := hrd
    have hTc : T (cta L (corrLane L c ρ)) = some t := by rw [hgcta]; exact hc
    have hf := (hfac hgl hgc hst hTc hAt hb (by omega) (by omega)).1
    have h1 := hv.corr.skip hgl hgc hst hd hAt hf hb (by omega)
      (fun t' ht' => by rw [hTc] at ht'; cases ht'; omega) hcont (by
        rintro ⟨k, a, vals, j, hs, hj, hceq, harr⟩
        obtain ⟨hgl', hg12⟩ := ht.tc_role (.inr hs)
        obtain ⟨y, hy⟩ := corr_f32 hv hgl hgc.1 hgc.2 hs vals[j] (List.getElem_mem hj)
        refine hex ⟨y, _, k, a, j, vals, hs, hj, by rw [hceq, hgcta, hgrow], ?_, ?_⟩
        · rw [← arrs_pFull hst]; exact harr
        · rw [List.getElem?_eq_getElem hj, hy])
    rw [hgcta, hgrow] at h1
    rw [le_antisymm hle h1, mul_one]


omit hX ht hH hlive hI htf hv hx hfac hsum in
/-- A correction lane is the correction lane of its CTA's row. -/
theorem corrLane_eq {g : Nat} (hc : IsCorr L g) : corrLane L (cta L g) (row L g) = g := by
  have hb := hp.block
  have hd := Nat.div_add_mod g L.block
  obtain ⟨h8, h12⟩ := hc
  unfold corrLane cta row
  unfold warp at h8 h12
  rw [hb] at hd h8 h12 ⊢
  omega

/-- **The final staging writes hold the rows' attention.** -/
theorem finalVals (hT : TileCover p L T) (hIn : ∀ c t, T c = some t → InputsAre p t (I c))
    (hB : ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReads p L X t (softLane L c st ρ)) (hms : MaxStoredR L X T) :
    FinalVals p L X T := by
  intro g k e a bs st d t hg hc hAt hk hloc hst hd hTc hval
  have hsp : a.loc.space = .shared := by rw [hloc]; rfl
  obtain ⟨st', d', hst', hd', hloc', -, i, a', vals, j, x, -, hld, hj, hcell, hpoll, hx', i2, ra,
    bs2, rs, -, hrd2, hb2, hrs, hbs⟩ := hv.corr.final hg hc hAt hk hsp
  obtain ⟨rfl, rfl⟩ := stageLoc_inj hst' hst hd' hd (hloc'.symm.trans hloc)
  obtain ⟨hcg, hok⟩ := hT.ok _ t hTc
  have hρ : row L g < 128 := by unfold row; omega
  have hO : InO st' (tcDataCell32 L g a' j) := by
    rw [hcell]; exact ⟨by simp only; omega, by simp only; omega⟩
  obtain ⟨st'', -, hcells, -, -⟩ := ht.corr_ld hg hc.1 hc.2 hld
  have hs2 : st'' = st' := by have := hcells j hj; unfold InO at this hO; omega
  subst hs2
  have hpa := hv.corr.final_round hg hc hld hcells hpoll hTc
  have hload := corr_load hp hX ht hH hlive hI htf hv.soft hx hg hc.1 hc.2 hld hj hO
    (corrBelow_of ht (corr_f32 hv) hO)
  rw [hcell, hpa, hx'] at hload
  simp only [Option.some.injEq, Value.float.injEq, true_and, Nat.add_sub_cancel_left] at hload
  have hrs' := hsum hg hc hst' hTc hrd2 (hb2 t hTc) hrs
  obtain ⟨S, hS, hSL⟩ :=
    scoresOf hp hX ht hH hlive htf.mma hI htf hT hIn _ t st'' _ hTc hst' hρ hval
  have hBr := hB _ t st'' _ hTc hst' hρ hval
  have hMs := hms hg hc hst' hTc hrd2 (hb2 t hTc)
  have hfold := row_fold hp hT hv hTc hst' hρ hval hS hSL hBr hMs
  have hIc := hIn _ t hTc
  have hgl : corrLane L (cta L g) (row L g) = g := corrLane_eq hp hc
  have hfin := row_final hp hT hv hTc hst' hρ hval hS hSL hBr hMs (d := d')
    (V := fun u k => (I (cta L g)).v u k d')
    (fun u hu k hk hkey => hIc.v u hu k hk (by unfold Params.keyCount at hkey; omega) d' hd)
    (a := fun u => acc L X (D (softLane L (cta L g) st'' (row L g))).P (I (cta L g)) st''
      ⟨cta L g, row L g, 256 + 128 * st'' + d'⟩ d' u)
    (by simp only [acc, before, pvSum, zero_add])
    (fun u hu => by
      have hle := hfold.1.le (u + 1) hu
      obtain ⟨i3, -, ra3, bs3, hAt3, hb3⟩ :=
        hv.corr.factor_rd hg hc hAt hk hloc hTc hst' (u + 1) (by omega) hu
      have hbe := before_eq hp hX ht hH hlive hI htf hv hx hfac hTc hcg hst' hρ hd
        hu ⟨i3, ra3, bs3, by rw [hgl]; exact hAt3, by rw [hgl]; exact hb3⟩
        ⟨i, by rw [hgl, hpa]; omega⟩ hle
      simp only [acc] at hbe ⊢
      rw [hbe]
      rfl)
  rw [hbs, hload, hrs']
  exact congrArg (fun z => (Value.float .f32 z).toBytes) hfin

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values
