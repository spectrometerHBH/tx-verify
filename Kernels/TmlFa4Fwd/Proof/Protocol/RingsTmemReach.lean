-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
public import Kernels.TmlFa4Fwd.Proof.Protocol.TmemOrder
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem
public import Lemmas.Protocol.ElectCount
import Lemmas.Hw.Tcgen05.TcDataCell

public section

/-! # The Tensor Memory rings' hand-offs, in the forms the safety orders use

The hand-offs of `Protocol/RingsTmem.lean` (`s_observes`, `o_observes`, `p_handoff`) restated
as the definitions of `Protocol/TmemOrder.lean` (`SFullHandoff`, `OFullHandoff`,
`PReadyHandoff`) and of `Protocol/Tmem.lean` (`TmemProto.o_observed`):

* a softmax poll of S-full observes the notification of the commit of its use
  (`sFullHandoff`), a correction poll of O-full that of the stage's only commit
  (`oFullHandoff`), and an MMA lane's poll of P-full synchronizes with every producer's arrival
  of its use (`pReadyHandoff`);
* a correction poll of stage 0's O-full object observes the completion of every MMA of its CTA
  (`o_observed`), given that the stage-0 O-full commit is the MMA lane's last tracked work
  (`OLast`, change request CR-7.T8). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.MbarRing Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The stage-0 O-full commit is after every MMA of its CTA, in its lane** (change request
CR-7.T8; old `Protocol/O/Done.lean`). -/
@[expose] def OLast (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e → e.kind = .tc (.commit sp) →
    sp.mbar = (Mb.oFull 0).loc L (cta L g) → ∀ {h j f}, h < L.threads → cta L h = cta L g →
      At X h j f → isMmaEv f = true → h = g ∧ j < k

/-- `OLast` is `MmaFacts.o0_last` (Iface batch 3). -/
theorem oLast (ht : ThreadFacts L X) : OLast L X := ht.mma.o0_last

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **SFull**: the S-full hand-off of `TmemOrder`. -/
theorem sFullHandoff (hspin : RingsTmem.SpinAll X) :
    SFullHandoff L X := by
  intro h j pc p acq sc hh hs he
  have hst : warp L h / 4 < 2 := by omega
  obtain ⟨i, pc', sp, rank, hget, hm, htg, hc, hn, hw⟩ :=
    s_observes hp hX ht hspin ⟨warp L h / 4, hst⟩ (h := h) (j := j) he rfl
  obtain ⟨hYl, hYc, -⟩ := RingsTmem.commitLane_spec hp ht (X := X)
    (RingsTmem.cta_lt (L := L) hh)
  have hacq := (ht.ring.wait (b := .sFull ⟨warp L h / 4, hst⟩) hh he rfl).2.1
  subst hacq
  refine ⟨(RingsTmem.commitLane L X (cta L h), i), sp, rank, sc, ⟨pc', hget⟩, hYc, ?_, ?_, htg,
    hn, hw, ?_⟩
  · show sp.mbar = (Mb.sFull ⟨warp L h / 4, hst⟩).loc L (RingsTmem.commitLane L X (cta L h) /
      L.block)
    have : RingsTmem.commitLane L X (cta L h) / L.block = cta L h := hYc
    rw [this]
    exact hm
  · simp only [Iface.commits, pre, polls, hYc] at hc
    simp only [Tm.sCommits, Tm.sPolls]
    have : RingsTmem.commitLane L X (cta L h) / L.block = h / L.block := hYc
    rw [this]
    exact hc
  · exact Unit.Gate.scopesMeet ⟨hYl, hh, hYc⟩ _ _

open Tm in
/-- A softmax load's S-full poll observes a commit after the tile's QK MMA. -/
theorem softMmaCover (hspin : RingsTmem.SpinAll X) {h i a j : Nat} {vals : List Value}
    (hh : h < L.threads) (hw : warp L h < 8) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) :
    ∃ x, MmaEv X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      sCommits L X x.1 (warp L h / 4) x.2 + 1 = sPolls L X h (warp L h / 4) i := by
  let st := warp L h / 4
  have hst : st < 2 := by dsimp [st]; omega
  obtain ⟨hcells, -, hcredit⟩ := ht.soft.ld_round hh hw hld
  have hpos : 1 ≤ sPolls L X h st i := by change _ ≤ sPolls L X h (warp L h / 4) i; omega
  obtain ⟨jw, pcw, par, acq, sc, -, hwj, hcount⟩ := UnitHandoff.exists_poll (X := X)
    (h := h) (f := i) (m := Tm.sFull L (h / L.block) st)
    (c := sPolls L X h st i - 1) (by change _ ≤ sPolls L X h st i; omega)
  obtain ⟨⟨g, k⟩, sp, -, -, hcom, hcta, hm, hord, -⟩ :=
    sFullHandoff hp hX ht hspin hh hw hwj
  obtain ⟨q, -, hq, -⟩ := ht.mma.qk_commit hst hcom hm
  obtain ⟨pc, da, db, he⟩ := hq.issue
  have hi : X.MmaIssue (g, q) (128 * st) _ _ _ := ⟨pc, he⟩
  obtain ⟨-, hmasks, -, hs⟩ := qk_spec_eq hq hi
  rw [hmasks, hs] at hi
  let cell := tcDataCell32 L h a j
  have hr : cell.lane < 128 := by
    simp only [cell, tcDataCell32, laneBase, laneOf, hp.block]
    omega
  have hcell : InS st cell := hcells j hj
  have hcol : cell.column - 128 * st < 128 := by unfold InS at hcell; omega
  have hbase : 128 * st + 128 ≤ 512 := by omega
  have hspec := qk_spec128 L (g / L.block) st (sCommits L X g st k) 7
  refine ⟨(g, q), ⟨_, _, _, _, hi⟩,
    ⟨_, _, _, _, cell.lane, cell.column - 128 * st, hi, ?_⟩, ?_⟩
  · rw [Tm.writeCell_zero hspec hbase, Tm.resultCell_128 hspec hbase hr hcol]
    have hcc : g / L.block = cell.cta := hcta
    have hcol' : 128 * st + (cell.column - 128 * st) = cell.column := by
      unfold InS at hcell
      omega
    rw [hcc, hcol']
  · have hqcount := hq.com
    change sPolls L X h st jw = sPolls L X h st i - 1 at hcount
    change sCommits L X g st k = sPolls L X h st jw at hord
    change sCommits L X g st q = sCommits L X g st k at hqcount
    change sCommits L X g st q + 1 = sPolls L X h st i
    omega

/-- **OFull**: the O-full hand-off of `TmemOrder`. -/
theorem oFullHandoff : OFullHandoff L X := by
  intro h j pc p st acq sc hh _ _ hst he
  obtain ⟨i, pc', sp, rank, hget, hm, htg, h0, hn, hw⟩ :=
    o_observes hp hX ht ⟨st, hst⟩ (h := h) (j := j) he
  obtain ⟨hYl, hYc, -⟩ := RingsTmem.commitLane_spec hp ht (X := X)
    (RingsTmem.cta_lt (L := L) hh)
  have hacq := (ht.ring.wait (b := .oFull ⟨st, hst⟩) hh he rfl).2.1
  subst hacq
  have hY : RingsTmem.commitLane L X (cta L h) / L.block = h / L.block := hYc
  refine ⟨(RingsTmem.commitLane L X (cta L h), i), sp, rank, sc, ⟨pc', hget⟩, hYc, ?_, ?_, htg,
    hn, hw, Unit.Gate.scopesMeet ⟨hYl, hh, hYc⟩ _ _⟩
  · show sp.mbar = (Mb.oFull ⟨st, hst⟩).loc L (RingsTmem.commitLane L X (cta L h) / L.block)
    rw [hY]
    exact hm
  · simp only [oCommits]
    rw [hY]
    have := RingsTmem.o_first hX ht hget hm
    simp only [polls, pre] at h0
    exact this.trans h0.symm

/-- **PPhase**: the P-full hand-off of every stage of every CTA. -/
theorem pReadyHandoff (hspin : RingsTmem.SpinAll X) :
    PReadyHandoff L X := by
  intro c st hst
  by_cases hc : c < L.grid
  · have H := p_handoff hp hX ht hspin ⟨st, hst⟩ hc
    intro h j pc p acq sc q ⟨hh, hcc, hm⟩ he hq g ⟨hg, hgc, hw⟩
    have hb := hp.block
    obtain ⟨a, ha⟩ : ∃ a : Fin 256, g = RingsTmem.pProd L c st a := by
      have hd := Nat.div_add_mod g L.block
      have hm' := Nat.mod_lt g (show 0 < L.block by omega)
      have hmc := Nat.mul_comm (g / L.block) L.block
      simp only [warp] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨g % L.block - 128 * st, by omega⟩, ?_⟩
        simp only [RingsTmem.pProd]
        subst hgc
        split <;> omega
      · refine ⟨⟨g % L.block - 128, by omega⟩, ?_⟩
        simp only [RingsTmem.pProd]
        subst hgc
        split <;> omega
    exact H h j pc p acq sc q ⟨hh, hcc, hm⟩ he hq g ⟨a, ha⟩
  · intro h _ _ _ _ _ _ ⟨hh, hcc, _⟩
    exact absurd (hcc ▸ RingsTmem.cta_lt (L := L) hh) hc

/-- **A correction poll of stage 0's O-full object observes every MMA of its CTA**
(`TmemProto.o_observed`), given `OLast`. -/
theorem o_observed (hO : OLast L X) {i : EvId} {h k pc par : Nat} {acq : Bool}
    {ws : MbarScope} (hi : Tmem.Access.IsMma X i) (hh : h < L.threads) (_ : IsCorr L h)
    (hc : cta L h = cta L i.1)
    (he : At X h k ⟨pc, .wait ((Mb.oFull 0).loc L (cta L h)) par true acq ws⟩) :
    AsyncCopy.AsyncObserved X i .mmaDone (h, k) acq ws := by
  obtain ⟨io, pc', sp, rank, hget, hm, htg, -, hn, hw⟩ := o_observes hp hX ht 0 (h := h) (j := k) he
  obtain ⟨hYl, hYc, -⟩ := RingsTmem.commitLane_spec hp ht (X := X)
    (RingsTmem.cta_lt (L := L) hh)
  obtain ⟨d, s, acc, mask, pci, hgi⟩ := hi
  have hil := Frame.lt_of_get hX hgi
  have hm' : sp.mbar = (Mb.oFull 0).loc L (cta L (RingsTmem.commitLane L X (cta L h))) := by
    rw [hYc]; exact hm
  obtain ⟨h1, h2⟩ := hO hYl hget rfl hm' hil (hc.symm.trans hYc.symm) hgi rfl
  obtain ⟨i1, i2⟩ := i
  simp only at h1 h2
  subst h1
  exact ⟨_, _, ⟨(_, io), sp, rank, rfl, ⟨rfl, h2, .inl ⟨d, s, acc, mask, pci, hgi⟩, sp, pc', hget⟩,
    ⟨pc', hget⟩, htg, hn⟩, hw⟩

end

/-! ## The second P gate -/

/-- **The softmax warp barriers' facts the second P gate uses** (change requests CR-7.T9 to
CR-7.T11; old `soft_wb_mask`, `soft_p2_wb`, `soft_st_wb`): a softmax warp barrier has the full
mask; an arrival on the second P object follows the lane's warp barrier of the tile; a store of
the columns `112 …` of tile `u` (`u + 1` S-full polls) comes after `u` warp barriers. -/
structure P2Extra (L : Launch) (X : Execution) : Prop where
  wb_full : ∀ {g b mask inst}, g < L.threads → warp L g < 8 → X.WarpBar (g, b) mask inst →
    mask = 4294967295
  p2_wb : ∀ {g k pc tx cnt rel sc} {st : Fin 2}, g < L.threads → warp L g < 8 →
    At X g k ⟨pc, .arrive ((Mb.p2Full st).loc L (cta L g)) tx cnt rel sc⟩ →
    ∃ b < k, ∃ mask inst, X.WarpBar (g, b) mask inst ∧
      warpBars X g b = arrs L X g k (.p2Full st)
  st_wb : ∀ {g i a} {vals : List Value}, g < L.threads → warp L g < 8 →
    X.TSt (g, i) a vals .s32x32b →
    (∀ j < vals.length, Tm.InPHigh (warp L g / 4) (tcDataCell32 L g a j)) →
    warpBars X g i + 1 = Tm.sPolls L X g (warp L g / 4) i

/-- The fields of `P2Extra` are `ThreadFacts` fields (Iface batch 4). -/
theorem p2Extra (ht : ThreadFacts L X) : P2Extra L X :=
  ⟨ht.soft.wb_full, ht.soft.p2_wb, ht.soft.st_wb⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **The second P hand-off**: an MMA lane's poll of a stage's second P object synchronizes with
every producer's arrival of its use. -/
theorem p2_handoff (hspin : RingsTmem.SpinAll X) (st : Fin 2)
    {c : Nat} (hc : c < L.grid) :
    MbarRing.UnitHandoff L X ((Mb.p2Full st).loc L c)
      (fun g => ∃ a, g = RingsTmem.p2Prod L X c st a)
      (fun h => h < L.threads ∧ cta L h = c ∧ IsMma L h) 0 := by
  refine (RingsTmem.p2Obj hp hX ht st hc).handoff hX (fun h ⟨hh, hcc, hm⟩ => ?_)
    (fun ⟨hh, hcc, _⟩ he => ?_) (fun {a h i j pc pc' p acq sc sc'} ⟨hh, hcc, _⟩ hi _ => ?_)
  · have := (tmemReach hp hX ht hspin).p2_reach st hh hm
    rwa [hcc] at this
  · subst hcc
    exact (ht.ring.wait hh he rfl).2.1
  · obtain ⟨hl, hca, -⟩ := RingsTmem.p2Prod_spec hp (X := X) hc st a
    exact MbarRing.Unit.Gate.scopesMeet ⟨hl, hh, by simp only [cta] at hca hcc; omega⟩ _ _

/-- An MMA after the second P-full poll of tile `u` follows the warp barrier of that tile
in every softmax lane of its stage and CTA. -/
theorem p2_barrier (hspin : RingsTmem.SpinAll X) (hP : P2Extra L X)
    {h u : Nat} {f : EvId} (hh : h < L.threads) (hw : warp L h < 8) (hf : MmaEv X f)
    (hc : f.1 / L.block = h / L.block) (hp2 : u + 1 ≤ Tm.p2Polls L X f.1 (warp L h / 4) f.2) :
    ∃ b mask inst, X.WarpBar (h, b) mask inst ∧ warpBars X h b = u ∧
      ∀ w < b, baseCausality L X (h, w) f := by
  obtain ⟨d, s, acc, mask, pci, hgi⟩ := hf
  have hfl := Frame.lt_of_get hX hgi
  have hfm : IsMma L f.1 := ht.mma.mma_role hfl hgi rfl
  have hst : warp L h / 4 < 2 := by omega
  have hcg : cta L h < L.grid := RingsTmem.cta_lt (L := L) hh
  have hfc : cta L f.1 = cta L h := hc
  -- the MMA lane's poll of the tile
  obtain ⟨j, pcw, par, acq, scw, hjf, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll (X := X)
    (h := f.1) (f := f.2) (m := (Mb.p2Full ⟨warp L h / 4, hst⟩).loc L (cta L h))
    (c := u) (by
      have : Tm.p2Polls L X f.1 (warp L h / 4) f.2 =
          okPolls ((Mb.p2Full ⟨warp L h / 4, hst⟩).loc L (cta L h)) ((X.tr f.1).take f.2) := by
        simp only [Tm.p2Polls, Tm.p2Full, Mb.loc, Mb.off]
        rw [show f.1 / L.block = cta L h from hfc]
      omega)
  -- the elected lane of the warp, and its arrival of the tile
  have H := p2_handoff hp hX ht hspin ⟨warp L h / 4, hst⟩ hcg
  set w : Fin 4 := ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩ with hwdef
  obtain ⟨hyl, hyc, hyw⟩ := RingsTmem.p2Prod_spec hp (X := X) hcg ⟨warp L h / 4, hst⟩ w
  set y := RingsTmem.p2Prod L X (cta L h) ⟨warp L h / 4, hst⟩ w with hydef
  obtain ⟨k, hk, hsy⟩ := H f.1 j pcw par acq scw (u) ⟨hfl, hfc, hfm⟩ hwj hcnt y
    ⟨w, rfl⟩
  obtain ⟨rs, ⟨tx, cnt, pck, hx⟩, -⟩ := id hsy
  have hyw8 : warp L y < 8 := by simp only [hwdef] at hyw; omega
  have hx' : At X y k ⟨pck, .arrive ((Mb.p2Full ⟨warp L h / 4, hst⟩).loc L (cta L y)) tx cnt
      true rs⟩ := by rw [hyc]; exact hx
  obtain ⟨by', hbk, mb, inst, hbw, hbu⟩ := hP.p2_wb hyl hyw8 hx'
  have hbu' : warpBars X y by' = u := by
    rw [hbu, ← hk]
    simp only [arrs, pre, hyc]
  have hsame : SameWarp L y h := by
    refine ⟨⟨hyl, hh, hyc⟩, ?_⟩
    show warp L y = warp L h
    simp only [hwdef] at hyw
    omega
  have hmy : ∀ j m inst, X.WarpBar (y, j) m inst → electMember m (laneOf L h) := by
    intro j m inst hb'
    rw [hP.wb_full hyl hyw8 hb']
    exact electMember_full L h
  have hmh : ∀ j m inst, X.WarpBar (h, j) m inst → electMember m (laneOf L y) := by
    intro j m inst hb'
    rw [hP.wb_full hh hw hb']
    exact electMember_full L y
  obtain ⟨x, hpar⟩ := WarpBar.partner hX hsame hbw (hmy _ _ _ hbw)
  have hord := WarpBar.ordinal_eq hX hsame hmy hmh hpar
  obtain ⟨m', inst', -, hbx⟩ := id hpar
  refine ⟨x, m', inst', hbx, hord.symm.trans hbu', fun w' hw' => ?_⟩
  have hW : baseCausality L X (h, w') (y, k) :=
    WarpBar.sync (sameWarp_symm hsame) hpar.symm hw' hbk (lt_len_of_at hx)
  exact hW.trans (H.hb (q := u) ⟨hfl, hfc, hfm⟩ hwj hcnt ⟨w, rfl⟩ hk.le hjf
    (lt_len_of_at hgi))

/-- **P2Gate**: a softmax store of the columns `112 …` of tile `u` is followed by its
`wait::st` and warp barrier, whose elected lane publishes to the second P-full object. -/
theorem p2Gate (hspin : RingsTmem.SpinAll X)
    (hP : P2Extra L X) : P2Gate L X := by
  intro h i a vals f hh hw hs hhi hf hc hp2
  have hsw := hP.st_wb hh hw hs hhi
  obtain ⟨x, m', inst', hbx, hord, hbefore⟩ :=
    p2_barrier hp hX ht hspin hP hh hw hf hc (u := warpBars X h i) (by omega)
  obtain ⟨pcb, hbget⟩ := id hbx
  obtain ⟨pcs, hsget⟩ := id hs
  have hix : i < x := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
    · have h2 := WarpBar.warpBars_succ hbx
      have h3 := countP_take_le Execution.isWarpBar (X.tr h) (show x + 1 ≤ i by omega)
      change warpBars X h (x + 1) ≤ warpBars X h i at h3
      omega
    · rw [hsget] at hbget
      cases hbget
  obtain ⟨wv, pcv, hiw, hwx, hwget, -⟩ := (ht.soft.st_round hh hw hs).2.2.2.2 x
    ⟨hix, _, hbget, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  exact ⟨wv, pcv, hiw, hwget, hbefore wv hwx⟩

end

/-! ## The routes of the correction accesses -/

/-- **The routes of the correction lanes' accumulator accesses** (change request CR-7.T12; old
`corr_route` and the tile count of `soft_bar`): an access of stage `st` with `q` P-full arrivals
before it is a rescale access after the lane's statistics `bar.sync` of ordinal `q`, whose softmax
partner's statistics arrival of ordinal `q` is a round's (after `q + 1` S-full polls), or a final
access after a successful O-full poll of the stage. -/
structure RouteExtra (L : Launch) (X : Execution) : Prop where
  o_access : ∀ {h i a st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
    (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) →
    (∃ j < i, ∃ pc, At X h j ⟨pc, .bar (statId st (warp L h - 8)) (some 64) .sync⟩ ∧
      bars X h j (statId st (warp L h - 8)) = Tm.pArr L X h st i ∧
      ∀ {g e pc' cnt md}, g < L.threads → cta L g = cta L h →
        warp L g = warp L h - 8 + 4 * st →
        At X g e ⟨pc', .bar (statId st (warp L h - 8)) cnt md⟩ →
        bars X g e (statId st (warp L h - 8)) = Tm.pArr L X h st i →
        Tm.sPolls L X g st e = Tm.pArr L X h st i + 1) ∨
    ∃ j < i, ∃ pc par acq sc, At X h j ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩

/-- `RouteExtra` is `CorrFacts.o_access` (Iface batch 4). -/
theorem routeExtra (ht : ThreadFacts L X) : RouteExtra L X := ⟨ht.corr.o_access⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

omit hp in
/-- **An MMA writing a cell of stage `st`'s accumulator is a PV MMA of the stage**, before the
stage's O-full commits of its lane. -/
theorem oCommits_of_cell {x : EvId} (hx : MmaEv X x) {cell : TcMma.Cell}
    (hc : X.MmaCell x cell) {st : Nat} (hO : Tm.InO st cell) : oCommits L X x.1 st x.2 = 0 := by
  obtain ⟨d, s, acc, mask, pcx, hxg⟩ := hx
  have hxl := Frame.lt_of_get hX hxg
  have hm := ht.mma.mma_role hxl hxg rfl
  obtain ⟨st', hst', u, jj, hk | hk⟩ := ht.mma.mma hxl hm hxg rfl
  · obtain ⟨rfl, rfl, -, rfl⟩ := qk_spec_eq hk ⟨pcx, hxg⟩
    obtain ⟨row, col, -, hcl, rfl⟩ := cell_of (qk_spec128 L _ st' u jj) (by omega)
      ⟨pcx, hxg⟩ hc
    simp only [Tm.InO] at hO
    omega
  · obtain ⟨rfl, rfl, -, rfl⟩ := pv_spec_eq hk ⟨pcx, hxg⟩
    obtain ⟨row, col, -, hcl, rfl⟩ := cell_of (pv_spec128 L _ st' u jj) (by omega)
      ⟨pcx, hxg⟩ hc
    simp only [Tm.InO] at hO
    obtain rfl : st = st' := by omega
    exact hk.oc

/-- **ORoute**: a rescale access of credit `q` follows the statistics rendezvous of ordinal `q`,
whose softmax arrival follows its `q + 1`-th S-full poll; a final access follows an O-full poll,
whose stage's accumulating MMAs are all before the stage's O-full commit. -/
theorem oRoute (hR : RouteExtra L X) : ORoute L X := by
  intro h i a st vals hh h8 h12 hl hcells
  have hb := hp.block
  have hil : i < (X.tr h).length := by
    rcases hl with ⟨pc, he⟩ | ⟨pc, he⟩ <;> exact lt_len_of_at he
  rcases hR.o_access hh h8 h12 hl hcells with ⟨j, hji, pcj, hbar, hord, hnf⟩ |
      ⟨j, hji, pc, par, acq, sc, hget⟩
  · left
    have hq : warp L h - 8 < 4 := by omega
    have hst : st < 2 := by
      by_contra hge
      have hgrp := ht.sched.bar_group hh hbar
      have hcnt := ht.sched.bar_count hh hbar rfl
      have hid : 11 ≤ statId st (warp L h - 8) := by simp only [statId]; omega
      generalize statId st (warp L h - 8) = id at hid hcnt hgrp
      rcases (show id = 11 ∨ id = 12 ∨ 13 ≤ id by omega) with rfl | rfl | h13
      · exact absurd hcnt (by decide)
      · exact absurd hcnt (by decide)
      · simp [barGroup, barStart, barTmem, barSoft, show ¬ id = 0 by omega,
          show ¬ id = 2 by omega, show ¬ id = 11 by omega, show ¬ id = 12 by omega,
          show ¬ (3 ≤ id ∧ id < 11) by omega] at hgrp
    have hcg : cta L h < L.grid := RingsTmem.cta_lt (L := L) hh
    obtain ⟨hg, hgc, hgt⟩ := RingsTmem.thread_of_tid hp hcg
      (t := 32 * (warp L h - 8 + 4 * st)) (by omega)
    set g := cta L h * L.block + 32 * (warp L h - 8 + 4 * st) with hgdef
    have hgw : warp L g = warp L h - 8 + 4 * st := by
      have : warp L g = tid L g / 32 := rfl
      rw [this, hgt, Nat.mul_div_cancel_left _ (by decide)]
    obtain ⟨i', pc', hi', hbo, -⟩ := RingsTmem.stat_rendezvous hp hX ht hst hq hh hbar
      (by omega) hg hgc hgw
    have hpo := hnf hg hgc hgw hi' (hbo.trans hord)
    obtain ⟨e, pce, pe, acqe, sce, hei, hget, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
      (X := X) (h := g) (f := i') (m := Tm.sFull L (g / L.block) st) (c := Tm.pArr L X h st i)
      (by simp only [Tm.sPolls] at hpo; omega)
    refine ⟨g, e, pce, pe, acqe, sce, hg, hgc, by omega, by omega, hget, hcnt, ?_⟩
    exact (RingsTmem.stat_sources ht hst hq).arrive_sync_baseCausality hX
      (RingsTmem.stat_shape hp hst hq) ⟨hg, hh, hgc⟩ hi' hbar (by omega)
      (by simpa only [bars, pre] using hbo) hei hji hil
  · right
    refine ⟨j, pc, par, acq, sc, hji, hget, fun x hx ⟨cell, hc, hO⟩ _ _ => ?_⟩
    rw [oCommits_of_cell hX ht hx hc hO]
    exact Nat.zero_le _

/-- The final correction load's credit is covered by the MMA lane's polls at the O-full
commit. Its rescale loads instead get the corresponding bound from the S-full hand-off. -/
@[expose] def CorrFinalCredit (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a st r pc par g k : Nat} {vals : List Value} {acq : Bool} {sc : MbarScope}
    {sp : TcCommit.Spec}, h < L.threads → IsCorr L h → st < 2 →
    X.TLd (h, i) a vals .s32x32b →
    (∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) → r < i →
    At X h r ⟨pc, .wait (Tm.oFull L (cta L h) st) par true acq sc⟩ →
    X.Commit (g, k) sp → cta L g = cta L h → sp.mbar = Tm.oFull L (cta L g) st →
    Tm.pArr L X h st i ≤ Tm.pPolls L X g st k

open Tm in
/-- A commit with enough P-full polls has a PV MMA that writes a given accumulator cell. -/
private theorem pv_of_commit {h a j g k st q : Nat} {sp : TcCommit.Spec} (hst : st < 2)
    (hcom : X.Commit (g, k) sp) (hcta : cta L g = cta L h)
    (hq : 1 ≤ q) (hbefore : q ≤ pPolls L X g st k) (hO : InO st (tcDataCell32 L h a j)) :
    ∃ x, MmaEv X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧ pPolls L X x.1 st x.2 = q := by
  obtain ⟨pc, he⟩ := hcom
  obtain ⟨-, -, -, hw, -⟩ := RingsTmem.commit_info ht (Frame.lt_of_get hX he) he rfl
  obtain ⟨k', -, hpv⟩ := ht.mma.pv_before (v := q - 1) hst hw he (.inr ⟨sp, rfl⟩) (by omega)
  obtain ⟨pc', db, he'⟩ := hpv.issue
  have hi : X.MmaIssue (g, k') (256 + 128 * st) _ _ _ := ⟨pc', he'⟩
  let cell := tcDataCell32 L h a j
  change InO st cell at hO
  have hlane : cell.lane < 128 := by
    simp only [cell, tcDataCell32, laneBase, laneOf, hp.block]
    omega
  have hcol : cell.column - (256 + 128 * st) < 128 := by
    unfold InO at hO
    omega
  have hbase : 256 + 128 * st + 128 ≤ 512 := by omega
  have hspec : Spec128
      ⟨pvDsc, db, db, g / L.block, g / L.block, some (128 * st + 64 + 8 * (0 : Fin 8).val), {}⟩
      (g / L.block) := ⟨.inr rfl, rfl, rfl⟩
  refine ⟨(g, k'), ⟨_, _, _, _, hi⟩,
    ⟨_, _, _, _, cell.lane, cell.column - (256 + 128 * st), hi, ?_⟩, ?_⟩
  · rw [Tm.writeCell_zero hspec hbase, Tm.resultCell_128 hspec hbase hlane hcol]
    have hcell : g / L.block = cell.cta := hcta
    have hcol' : 256 + 128 * st + (cell.column - (256 + 128 * st)) = cell.column := by
      unfold InO at hO
      omega
    rw [hcell, hcol']
  · have := hpv.p
    change pPolls L X g st k' = q
    omega

open Tm in
/-- Correction loads get their PV coverage through the rescale and final hand-offs. -/
theorem corrMmaCover (hspin : RingsTmem.SpinAll X) (hfinal : CorrFinalCredit L X) :
    TcCorrCoverage L X where
  corr_cover := by
    intro h i a j st vals hh h8 h12 hld hj hO
    obtain ⟨st', hst, hcells, -, hq⟩ := ht.corr.ld_round hh h8 h12 hld
    have heq : st = st' := by
      have hO' := hcells j hj
      unfold InO at hO hO'
      omega
    subst st'
    rcases oRoute hp hX ht (routeExtra ht) hh h8 h12 (.inl hld) hcells with hS | hF
    · obtain ⟨y, e, pc, par, acq, sc, hy, hyc, hyw, hyst, he, hord, -⟩ := hS
      subst st
      obtain ⟨⟨g, k⟩, sp, -, -, hc, hcta, hm, hcnt, -⟩ :=
        sFullHandoff hp hX ht hspin hy hyw he
      obtain ⟨r, hr, hk, -⟩ := ht.mma.qk_commit hst hc hm
      exact pv_of_commit hp hX ht hst hc (hcta.trans hyc) hq
        (by
          rw [← hord, ← hcnt, ← hk.p]
          exact pPolls_mono (by omega)) hO
    · obtain ⟨r, pc, par, acq, sc, hr, he, -⟩ := hF
      obtain ⟨⟨g, k⟩, sp, -, -, hc, hcta, hm, -⟩ := oFullHandoff hp hX ht hh h8 h12 hst he
      exact pv_of_commit hp hX ht hst hc hcta hq
        (hfinal hh ⟨h8, h12⟩ hst hld hcells hr he hc hcta hm) hO

/-- **The hand-offs the Tensor Memory orders need** (`TmemOrder.TcHandoffs`). -/
theorem tcHandoffs (hspin : RingsTmem.SpinAll X) : TcHandoffs L X :=
  ⟨sFullHandoff hp hX ht hspin, pReadyHandoff hp hX ht hspin,
    p2Gate hp hX ht hspin (p2Extra ht), oFullHandoff hp hX ht, oRoute hp hX ht (routeExtra ht)⟩

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
