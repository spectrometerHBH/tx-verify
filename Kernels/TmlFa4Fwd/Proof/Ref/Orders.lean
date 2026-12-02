-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmemReach
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoadLife
public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.FactsSched
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftLedger
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Progress.Descent
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Operands
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRounds
public import Kernels.TmlFa4Fwd.Proof.Assembly.Correct
public import Kernels.TmlFa4Fwd.Proof.Ref.BoundRanks
import Kernels.TmlFa4Fwd.Proof.Progress.Bar
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Lemmas.Hw.Tensor.LoadBox
import Tactics.KernelRfl
import Lemmas.Protocol.RegionOrder
import Lemmas.Protocol.Region
import Lemmas.Protocol.StagingHandoff
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5

public section

/-! # Memory-order and protocol premises at the trace level (`Ref/Orders.lean`)

The remaining protocol premises of `Assembly.correct_of_contract` that need trace facts beyond the
thread interface: the correction lanes' final credit (`Orders.Final`), the Bias ring's and the Q
copies' orders and the output reads (`Orders.Bias`), and the K/V ring's orders and the MMA operand
sources (`Orders.KV`); the assembled premises are in `Orders`. The loaders' global reads
(`Orders.GlobLd`) are in `Ref/BoundRanks.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Final
open PTX PTX.V5 Iface
open PTX.V5.Domain (commitsTo)

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- At an O-full commit the MMA lane has polled P-full once for each S-full commit of the
stage. -/
theorem o_commit_s_le_p (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) {g k : Nat} {e : Event}
    {sp : TcCommit.Spec} {st : Fin 2} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tc (.commit sp)) (hmb : sp.mbar = (Mb.oFull st).loc L (cta L g)) :
    commits L X g k (.sFull st) ≤ polls L X g k (.pFull st) := by
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := TraceMma.commit_full hp hX htr hring hg he hk
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hloc, TraceMma.loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  rw [TraceMma.commits_cnt, TraceMma.polls_cnt, hQ.1.com, hQ.1.acq, hs]
  simp only [↓reduceIte, Mb.off]
  fin_cases c <;> fin_cases st <;>
    simp [Mma.cmO, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.Site.ord] at ho ⊢ <;> omega

/-- A correction lane's load of stage `st`'s accumulator comes after one more statistics sync of
the stage than P-full arrivals of the stage. -/
theorem ld_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {h i a st : Nat} {vals : List Value}
    (hw : IsCorr L h) (hl : X.TLd (h, i) a vals .s32x32b)
    (hc : ∀ j < vals.length, Tm.InO st (tcDataCell32 L h a j)) :
    bars X h i (statId st (warp L h - 8)) = Tm.pArr L X h st i + 1 := by
  obtain ⟨pc, he⟩ := hl
  have hq := TraceCorr.inrole_tc hp hX htr hw he
  obtain ⟨d, -, ⟨-, r, hcnt⟩, -, hcase⟩ := TraceCorr.tld_info hp hX hq he
  rcases hcase with ⟨st', c, hs, rfl, hlen⟩ | ⟨st', j, hs, rfl, hlen⟩
  · have h0 := hc 0 (by omega)
    rw [TraceCorrSite.cell_rld hp] at h0
    unfold Tm.InO at h0
    simp only at h0
    have hst : st = st'.val := by omega
    subst hst
    rw [TraceCorr.pArr_eq, TraceCorr.cnt_bars (.sb st') rfl, hcnt, hcnt, hs]
    rcases TraceCorr.fin2 st' with rfl | rfl <;> simp [TraceCorr.cnt,
      TraceCorr.vec] <;> omega
  · have h0 := hc 0 (by omega)
    rw [TraceCorrSite.cell_fld hp] at h0
    unfold Tm.InO at h0
    simp only at h0
    have hst : st = st'.val := by omega
    subst hst
    rw [TraceCorr.pArr_eq, TraceCorr.cnt_bars (.sb st') rfl, hcnt, hcnt, hs]
    rcases TraceCorr.fin2 st' with rfl | rfl <;> simp [TraceCorr.cnt,
      TraceCorr.vec] <;> omega


/-- **The final correction load's credit**: a correction lane's load of stage `st`'s accumulator
has made no more P-full arrivals of the stage than the MMA lane's P-full polls at its O-full
commit. The load follows the lane's statistics sync of ordinal `pArr`, whose softmax partner
has passed `pArr` S-full polls; the last of them observes an S-full commit of ordinal
`pArr - 1`, which precedes the O-full commit, where the lane has polled P-full once per S-full
commit. -/
theorem corrFinalCredit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) (ha : AsyncFacts L m X) :
    Protocol.CorrFinalCredit L X := by
  intro h i a st r pc par g k vals acq sc sp hh hw hst hld hcells _ _ hcom hcta hmb
  have hb := ld_bars hp hX htr hw hld hcells
  set A := Tm.pArr L X h st i
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  set q := warp L h - 8
  have hq : q < 4 := by have := hw.2; omega
  -- the lane's statistics sync of ordinal `A`
  have hlt : A < (pre X h i).countP (Execution.isBarId (statId st q)) := by
    change A < bars X h i (statId st q)
    omega
  obtain ⟨j, hji, hjc, ⟨pcb, kd⟩, hjget, hkind⟩ := TraceCorr.nth_event (X := X) _ hlt
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true] at hkind
  case bar id cnt md =>
  have hid : id = statId st q := of_decide_eq_true hkind
  subst hid
  have hmd : md = .sync := by
    rcases ht.sched.stat_mode hh hst hq hjget with ⟨h1, -⟩ | ⟨-, h1⟩
    · have := hw.1; omega
    · exact h1
  subst hmd
  have hilen : i < (X.tr h).length := by
    obtain ⟨pcl, hl⟩ := hld
    exact (List.getElem?_eq_some_iff.mp hl).1
  -- its softmax partner
  have hcg : cta L h < L.grid := Protocol.RingsTmem.cta_lt (L := L) hh
  obtain ⟨hy, hyc, hyt⟩ :=
    Protocol.RingsTmem.thread_of_tid hp hcg (t := 32 * (q + 4 * st)) (by omega)
  set y := cta L h * L.block + 32 * (q + 4 * st)
  have hyw : warp L y = q + 4 * st := by
    have : warp L y = tid L y / 32 := rfl
    rw [this, hyt, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨i', pc', hi', hbi', -⟩ := Protocol.RingsTmem.stat_rendezvous hp hX ht hst hq hh hjget
    (by omega) hy hyc hyw
  have hsoft : IsSoft L y := by simp only [IsSoft]; omega
  have hss : softStage L y = st := by simp only [softStage]; omega
  have hw4 : warp L y % 4 = q := by omega
  have hfin : (⟨softStage L y % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨st, hst⟩ :=
    Fin.ext (by simp only [hss]; exact Nat.mod_eq_of_lt hst)
  have hpolls : A ≤ polls L X y i' (.sFull ⟨st, hst⟩) := by
    have harr := ht.soft.stat_arrive hy hsoft hi' (by rw [hss, hw4])
    rw [hfin] at harr
    have : bars X y i' (statId st q) = A := by
      rw [hbi']
      exact hjc
    omega
  -- the S-full poll of ordinal `A - 1` and the commit it observes
  obtain ⟨w, pcw, pw, aw, sw, -, hwget, hwcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (h := y) (f := i')
      (m := (Mb.sFull ⟨st, hst⟩).loc L (cta L y)) (c := A - 1)
      (by change A - 1 + 1 ≤ polls L X y i' (.sFull ⟨st, hst⟩); omega)
  have hw8 : warp L y < 8 := hsoft
  have hwq : warp L y / 4 = st := hss
  obtain ⟨x, s, -, -, hxc, hxcta, hxm, hxcnt, -⟩ :=
    Protocol.sFullHandoff hp hX ht ha.spin hy hw8 (by rw [hwq]; exact hwget)
  rw [hwq] at hxcnt hxm
  have hsP : Tm.sPolls L X y st w = A - 1 := hwcnt
  rw [hsP] at hxcnt
  -- the S-full commit is the MMA lane's, before its O-full commit
  obtain ⟨pck, hkget⟩ := hcom
  have hmb' : sp.mbar = (Mb.oFull ⟨st, hst⟩).loc L (cta L g) := hmb
  obtain ⟨pcx, hxget⟩ := hxc
  have hg : g < L.threads := Frame.lt_of_get hX hkget
  have hx1 : x.1 < L.threads := Frame.lt_of_get hX hxget
  have hxg : x.1 = g := by
    have e1 := Protocol.RingsTmem.commit_lane hX ht hx1 hxget rfl
    have e2 := Protocol.RingsTmem.commit_lane hX ht hg hkget rfl
    rw [e1, e2]
    change Protocol.RingsTmem.commitLane L X (x.1 / L.block) =
      Protocol.RingsTmem.commitLane L X (g / L.block)
    rw [hxcta]
    exact congrArg _ (hyc.trans hcta.symm)
  obtain ⟨x1, x2⟩ := x
  simp only at hxg
  subst hxg
  obtain ⟨i0, hi0, hqk, pce, mk, inst, ld, hel⟩ :=
    ht.mma.qk_commit hst ⟨pcx, hxget⟩ hxm
  obtain ⟨pcq, da, db, hqget⟩ := hqk.issue
  obtain ⟨-, hi0k⟩ := ht.mma.o_last hg hkget rfl hmb' hg rfl hqget rfl
  have hx2 : x2 < k := by
    subst hi0
    rcases Nat.lt_or_ge (i0 + 2) k with h1 | h1
    · exact h1
    · exfalso
      rcases Nat.lt_or_eq_of_le h1 with h2 | h2
      · have : i0 + 1 = k := by omega
        subst this
        rw [hel] at hkget
        cases hkget
      · subst h2
        rw [hxget] at hkget
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq,
          TcKind.commit.injEq] at hkget
        obtain ⟨-, rfl⟩ := hkget
        rw [hmb] at hxm
        simp only [Loc.mk.injEq] at hxm
        omega
  have hcnt := Protocol.count_lt_at (P := commitsTo (Tm.sFull L (x1 / L.block) st))
    (X := X) hxget (by simp [commitsTo, hxm]) hx2
  have hle := o_commit_s_le_p hp hX htr ht.ring hg hkget rfl hmb'
  change Tm.sCommits L X x1 st x2 + 1 ≤ commits L X x1 k (.sFull ⟨st, hst⟩) at hcnt
  change A ≤ polls L X x1 k (.pFull ⟨st, hst⟩)
  simp only at hxcnt
  omega


end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Final

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
open PTX PTX.V5 Iface AsyncCopy
open PTX.V5.Domain (commitsTo)
open PTX.MbarRing

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## No read touches the output regions (`OrderPremises.output_reads`) -/

/-- **The generic global reads are input bytes** (thread-layer fact: the scheduler, used-K and
page-table words the roles' 37 `ld.global` sites read). -/
@[expose] def GlobalReads (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a bs l}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .global →
    a.Covers l → ∃ r ∈ p.inputRegions, r.Contains l

/-- An input byte is not an output byte. -/
theorem not_out (hp : Pre p L m) {r : Region} (hr : r ∈ p.inputRegions) {l : Loc}
    (hl : r.Contains l) (ho : p.oRegion.Contains l ∨ p.lseRegion.Contains l) : False := by
  obtain ⟨h1, h2⟩ := hp.separate.2 r hr
  obtain ⟨-, -, c1, c2⟩ := hl
  unfold Region.Apart at h1 h2
  rcases ho with ⟨-, -, o1, o2⟩ | ⟨-, -, o1, o2⟩ <;> omega

/-- A byte a K/V copy reads is in the K or V cache. -/
theorem copy_src_input {sp : AsyncCopy.Spec} {l : Loc}
    (h : sp.src.size = 0 ∨
      (sp.src.size = 16 ∧ ∃ lay : CacheLayout, ∃ page hd r d, (lay = p.kLayout ∨ lay = p.vLayout) ∧
        page < p.pages ∧ hd < p.kvHeads ∧ r < 16 ∧ d < 128 ∧ d % 8 = 0 ∧
        sp.src.loc = lay.loc page hd r d))
    (hc : sp.src.Covers l) : ∃ r ∈ p.inputRegions, r.Contains l := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rcases h with h0 | ⟨h16, lay, page, hd, r, d, hlay, hpg, hh, hr, hd1, hd8, hloc⟩
  · omega
  refine ⟨lay.region p.pages p.kvHeads, ?_, ?_⟩
  · rcases hlay with rfl | rfl <;> simp [Params.inputRegions]
  rw [hloc] at c1 c2 c3 c4
  have e1 := Nat.mul_le_mul_right lay.pageStride (show page ≤ p.pages - 1 by omega)
  have e2 := Nat.mul_le_mul_right lay.headStride (show hd ≤ p.kvHeads - 1 by omega)
  have e3 := Nat.mul_le_mul_right lay.rowStride (show r ≤ 15 by omega)
  simp only [CacheLayout.loc, globalLoc] at c1 c2 c3 c4
  refine ⟨c1, c2, ?_, ?_⟩ <;> simp only [CacheLayout.region] <;> omega

/-- **No read touches the output or LSE bytes.** -/
theorem output_reads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hD : ∃ D, ValueFacts p L X (Thread.tileMap p L) D) (hG : GlobalReads p L X)
    {r : AsyncCopy.Ref} {a : Acc} {l : Loc} (hi : X.Intent r a false) (hc : a.Covers l)
    (ho : p.oRegion.Contains l ∨ p.lseRegion.Contains l) : False := by
  have hgl : l.space = .global := by rcases ho with h | h <;> exact h.1
  have hsp : a.loc.space = .global := hc.1.symm.trans hgl
  rcases r with ⟨g, k⟩ | ⟨⟨g, k⟩, part⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨_, -, h⟩ | ⟨o, n, pc, he⟩
    · obtain ⟨r, hr, hl⟩ := hG (Frame.lt_of_get hX he) he hsp hc
      exact not_out hp hr hl ho
    · cases h
    · exact noActualRmw hX ⟨pc, he⟩
  · obtain ⟨hw, hfp⟩ := hi
    cases part with
    | mmaRead isB idx =>
      obtain ⟨hz, hf⟩ := hfp
      rw [Execution.mmaFootprint_shared hf] at hsp; cases hsp
    | readCopy =>
      rcases hfp with ⟨sp, ⟨pc, he⟩, rfl⟩ | ⟨pc, he⟩
      · have hg := Frame.lt_of_get hX he
        obtain ⟨D, hV⟩ := hD
        obtain ⟨r, hr, hl⟩ := copy_src_input (hV.ld.kv_any hg (hmem.copy_ld hg he) he) hc
        exact not_out hp hr hl ho
      · exact hmem.no_bulkPrefetch (Frame.lt_of_get hX he) he
    | readLoad x y z =>
      obtain ⟨sp, al, hii, hl, hz⟩ := hfp
      rw [TensorCopy.readLoc_source] at hl
      simp only [Option.bind_eq_some_iff] at hl
      obtain ⟨slot, -, hl⟩ := hl
      split at hl
      · rename_i b hb
        obtain ⟨-, r, hr, hrc⟩ :=
          ValuesLoader.tensor_inputs hp hX htr ht.ring _ _ _ hii slot b hb
        have hal : a.loc = l := Protocol.loc_of_one hz hc
        rw [← hal, ← Option.some.inj hl] at ho
        exact not_out hp hr hrc ho
      · cases hl
    | readStore x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl, -⟩ := hfp
      have hg := Frame.lt_of_get hX he
      obtain ⟨st, hst, -⟩ := ht.epi.store hg (hmem.store_epi hg he) he rfl
      rw [(Protocol.contains_bounds (r := .staging st) (fun h => by cases h)
        (hst _ _ _ _ hl)).1] at hsp
      cases hsp
    | readPrefetch x y z =>
      obtain ⟨sp, al, hii, -⟩ := hfp
      exact noTensorPrefetch hX hii
    | oldElem j =>
      obtain ⟨sp, r, ⟨pc, he⟩, hr, -⟩ := hfp
      rw [(actualCopyShape hX ⟨pc, he⟩).whole] at hr; cases hr
    | oldStore x y z =>
      obtain ⟨sp, al, hii, hr, -⟩ := hfp
      rw [(actualTensorStoreForm hX hii).2.2] at hr; cases hr
    | _ => first | exact hfp.elim | simp [Part.writes] at hw


/-! ## The Q copies are read before the O-full commits (`CopyUses.q`) -/

/-- An O-full commit follows an S-full commit of each stage. -/
theorem s_before_o (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) {g k pc : Nat}
    {sp : TcCommit.Spec} {st : Fin 2} (hg : g < L.threads)
    (he : At X g k ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = (Mb.oFull st).loc L (cta L g))
    (s : Fin 2) : 1 ≤ commits L X g k (.sFull s) := by
  obtain ⟨-, d, c, r, -, hs, hQ, hloc⟩ := TraceMma.commit_full hp hX htr hring hg he rfl
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hloc, TraceMma.loc_bl] at hm; exact (TraceMma.bl_inj.mp hm).trans rfl
  rw [TraceMma.commits_cnt, hQ.1.com, hs]
  simp only [↓reduceIte, Mb.off]
  fin_cases c <;> fin_cases st <;> fin_cases s <;>
    simp [Mma.cmO, Mma.commitAt, Mma.pq, Mma.Site.ord] at ho ⊢


/-- **A Q copy's byte is read by a QK MMA of its CTA, after the copy, once a correction lane
of the CTA has passed an O-full poll** (`CopyUses.q`). -/
theorem copyUses_q (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (ha : AsyncFacts L m X) {g k pc al : Nat} {sp : TensorCopy.Spec} {x y z : Nat} {l : Loc}
    {h j pcw par : Nat}
    {acq : Bool} {sc : MbarScope} {st sto : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hm : sp.mbar = (Mb.qFull st).loc L (cta L g)) (hh : h < L.threads) (_hc : IsCorr L h)
    (hhc : cta L h = cta L g)
    (hwj : At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩) :
    ∃ zm km d sp1 acc mask idx, cta L zm = cta L g ∧ X.MmaIssue (zm, km) d sp1 acc mask ∧
      idx < 4096 ∧ sp1.byteLoc .a idx = some l ∧
      modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (zm, km) (.mmaRead false idx)) := by
  have hg := Frame.lt_of_get hX hget
  -- the observed O-full commit, on the CTA's commit lane
  obtain ⟨i, pc', sp', rank, hci, hmi, -⟩ := Protocol.o_observes hp hX ht sto hwj
  obtain ⟨hyl, hyc, -⟩ := Protocol.RingsTmem.commitLane_spec hp ht
    (Protocol.RingsTmem.cta_lt hh)
  set y := Protocol.RingsTmem.commitLane L X (cta L h) with hydef
  rw [← hyc] at hmi
  -- an S-full commit of the Q stage before it, and the QK MMAs of its tile
  have h1 := s_before_o hp hX htr ht.ring hyl hci hmi st
  unfold commits pre at h1
  obtain ⟨k1, ⟨pc1, kd1⟩, -, he1, hc1, -⟩ := V5.Core.exists_nthEv (X := X) (g := y) (n := 0) h1
  obtain ⟨sp1, rfl, hm1⟩ : ∃ sp1, kd1 = .tc (.commit sp1) ∧
      sp1.mbar = (Mb.sFull st).loc L (cta L y) := by
    unfold commitsTo at hc1
    split at hc1
    · rename_i s1 hk
      simp only at hk
      subst hk
      exact ⟨s1, rfl, by simpa using hc1⟩
    · cases hc1
  -- the Q byte's box and step
  have hcc : l.cta = cta L g := ht.ld.tma_cta hg hget hw
  have hbox := ht.ld.q_box hg hget hm hw
  have hn2 := ht.ld.q_once hg hget hm
  set n := issues L X g k (.qFull st) with hn
  have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
  have hst := st.isLt
  simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hst] at hbox
  set base := L.sharedBase + (3072 + 32768 * st.val) + 16384 * n with hbase
  have hb128 : base % 128 = 0 := by omega
  obtain ⟨j4, hj4, idx, hidx, hcov⟩ := Tm.qk_cover hb128 (off := l.addr - base) (by omega)
  have hjl : 4 * n + j4 < 8 := by omega
  obtain ⟨i', -, hq⟩ := ht.mma.s_commit hyl he1 rfl hm1 ⟨4 * n + j4, hjl⟩
  obtain ⟨pcq, da, db, hiq⟩ := hq.issue
  have hmma : X.MmaIssue (y, i') _ _ _ _ := ⟨pcq, hiq⟩
  obtain ⟨hsa, -⟩ := hq.descs hmma
  obtain ⟨-, st', hb'⟩ := hmem.tma_box hg hget hw
  have hls : l.space = .shared := by
    rcases hb' with ⟨-, hc'⟩ | ⟨-, hc'⟩
    · exact (Protocol.contains_bounds (r := .q st') (fun h => by cases h) hc').1
    · exact (Protocol.contains_bounds (r := .bias st') (fun h => by cases h) hc').1
  have hyb : y / L.block = cta L g := hyc.trans hhc
  have hlq : l = ⟨.shared, y / L.block, base + (l.addr - base)⟩ := by
    obtain ⟨s1, c1, a1⟩ := l
    simp only at hls hcc hbox ⊢
    rw [hls, hyb, ← hcc]
    congr 1
    omega
  have hbl : (⟨Tm.qkDsc, da, db, y / L.block, y / L.block, none, {}⟩ : TcMma.OperandSpec).byteLoc
      .a idx = some l := by
    rw [hlq]
    refine (hcov _ (y / L.block) rfl rfl rfl).1 ?_
    rw [hsa]
    simp only [Tm.qkA]
    congr 1
    have e1 : (4 * n + j4) / 4 = n := by omega
    have e2 : (4 * n + j4) % 4 = j4 := by omega
    rw [e1, e2, hbase]
    omega
  refine ⟨y, i', _, _, _, _, idx, hyc.trans hhc, hmma, hidx, hbl, ?_⟩
  exact Protocol.q_read hp hX ht (Protocol.loadExtra ht) ha.spin (Protocol.loadPlaces ht) hget hw hm
    hq (Protocol.mma_covers hmma (isB := false) hbl) (hcc.trans (hyc.trans hhc).symm)


/-! ## The Bias copies at a byte (`LoadOrdersRest.bias_tma`) -/

theorem take_mono (l : List Event) (f : Event → Bool) {j k : Nat} (h : j ≤ k) :
    (l.take j).countP f ≤ (l.take k).countP f :=
  (List.take_sublist_take_left h).countP_le

/-- **The Bias boxes** (change request CR-7.L11, a loader-trace fact): the `n`-th Bias copy of a
stage writes box `n % 2` of the stage's Bias buffer. -/
@[expose] def BiasBox (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a x y z} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.biasFull st).loc L (cta L g) →
    TensorCopy.writeLoc sp x y z = some l →
    L.sharedBase + 166912 + 32768 * st.val + 16384 * (issues L X g k (.biasFull st) % 2) ≤
        l.addr ∧
      l.addr < L.sharedBase + 166912 + 32768 * st.val +
        16384 * (issues L X g k (.biasFull st) % 2) + 16384

/-! ### The Bias boxes from the loader trace -/

section BoxProof
open PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

private theorem bias_tab : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match kernel.code[tcPc tg c]? with
    | some ⟨none, .cpTensor false false 2535 doff _ _ _ _ none .tile _⟩ =>
      (!(tg.val == 1 || tg.val == 4 || tg.val == 6) || doff == 166912 + 16384 * (c.val : Int)) &&
      (!(tg.val == 3 || tg.val == 5) || doff == 199680 + 16384 * (c.val : Int))
    | _ => false)) = true := by kernel_rfl

private theorem bias_code (tg : Fin 7) (c : Fin 2) : ∃ doff map cs mb moff hint,
    kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false 2535 doff map cs mb moff none
      .tile hint⟩ ∧
    ((tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6) → doff = 166912 + 16384 * (c.val : Int)) ∧
    ((tg.val = 3 ∨ tg.val = 5) → doff = 199680 + 16384 * (c.val : Int)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp bias_tab tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  split at h
  · rename_i doff map cs mb moff hint hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    refine ⟨doff, map, cs, mb, moff, hint, hc, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h.1 with h2 | h2
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
        omega
      · exact h2
    · rcases h.2 with h2 | h2
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
        omega
      · exact h2
  · cases h

private theorem bias_base {g pc mb : Nat} {doff moff : Int} {map : Opnd} {cs : List Opnd}
    {hint : Option Opnd} {t : TState} {ins : Instr} {e : Event} {o : Option TState} {a : Nat}
    {sp : TensorCopy.Spec}
    (hcode : kernel.code[pc]? = some ⟨none, .cpTensor false false 2535 doff map cs mb moff none
      .tile hint⟩)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .tensorIssue a sp)
    (hsb : t.regs 2535 = some (w32 (sbW L))) :
    sp.sharedBase = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 (sbW L) + BitVec.ofInt 64 doff)).toNat⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have h := ValuesLoader.tensor_issue hf hk
  obtain ⟨dst, -, -, hdst, -, -, -, hsbase, -⟩ := ValuesLoader.copy_parts h
  rw [hsbase]
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hdst
  exact hdst.symm

private theorem bias_desc {a : Nat} {sp : TensorCopy.Spec}
    (hM : L.tensorMaps a = some ⟨sp.outer, sp.descriptor⟩)
    (hq : L.tensorMaps a = some ⟨2, p.biasMap⟩) :
    TensorTile.count sp.descriptor.box 0 = 64 ∧ TensorTile.rows sp.descriptor.box = 128 ∧
      sp.descriptor.format.bytes = 2 ∧ sp.descriptor.swizzle = .b128 := by
  have hd := Option.some.inj (hM.symm.trans hq)
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at hd
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  simp [Params.biasMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
    TensorDescriptor.Format.bytes]

private theorem bias_addr (hp : Pre p L m) (o : Int) (h0 : 0 ≤ o) (h1 : o < 2 ^ 20) :
    (truncBits 32 (truncBits 32 (sbW L) + BitVec.ofInt 64 o)).toNat = L.sharedBase + o.toNat := by
  have hs := hp.shared.2.1
  simp only [sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- **The Bias boxes** (`BiasBox`, CR-7.L11) from the loader trace: the TMA group of a Bias
copy, its ledger's count, and the shared offset of its site. -/
theorem biasBox (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) : BiasBox L X := by
  intro g k pc a x y z l sp st hg he hm hw
  obtain ⟨tg, c, v, kk, t, ins, o, hσ, hat, hc, hf, hE⟩ :=
    ValuesLoader.issue_at hp hX htr hring hg he rfl
  have hmb : sp.mbar = smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 := by
    rcases hE with ⟨a', s', hk', hm'⟩ | ⟨f, hu⟩
    · simp only [Kind.tensorIssue.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact hm'
    · cases hu
  rw [hm] at hmb
  have hst := st.isLt
  have hgrp : (st.val = 0 ∧ (tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6)) ∨
      (st.val = 1 ∧ (tg.val = 3 ∨ tg.val = 5)) := by
    rcases tg with ⟨_ | _ | _ | _ | _ | _ | _ | n, htg⟩ <;> simp only [tmaBarSpec] at hmb
    · rw [TraceLoader.loc_sb' hp (.qFull 0) (o := 0) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this
    · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this; simp
    · rw [TraceLoader.loc_sb' hp (.qFull 1) (o := 8) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this
    · rw [TraceLoader.loc_sb' hp (.biasFull 1) (o := 328) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this; simp
    · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this; simp
    · rw [TraceLoader.loc_sb' hp (.biasFull 1) (o := 328) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this; simp
    · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
      have := TraceMma.mb_loc_inj hmb; cases this; simp
    · omega
  -- the ledger's count of the stage's copies
  obtain ⟨j, A, R, t6, hw', hC, -, -⟩ :=
    TraceLoader.led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  have hW : TraceLoader.Won L X g = true := hw'.2.1 rfl
  have hcnt : issues L X g k (.biasFull st) % 2 = c.val := by
    rw [(hC.1 _).2.2.1]
    have hc2 := c.isLt
    obtain ⟨tg, htg⟩ := tg
    obtain ⟨st, hst'⟩ := st
    obtain ⟨c, hcc⟩ := c
    rcases hgrp with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> subst h <;>
      interval_cases c <;>
      simp [TraceLoader.FI, TraceLoader.snap, TraceLoader.ph, TraceLoader.prog,
        TraceLoader.issOf, TraceLoader.wb, TraceLoader.late4, hW] <;> omega
  -- the shared base of the site
  have hsb := ValuesLoader.sb_reg hat
  obtain ⟨doff, map, cs, mb, moff, hint, hcode, hd0, hd1⟩ := bias_code tg c
  have hbase := bias_base hcode hc hf rfl hsb
  obtain ⟨dreg, doff', cs', mb', moff', h⟩ := ValuesLoader.tc_fires hc hf rfl
  have hM := (ValuesLoader.copy_mapAddress (ValuesLoader.copy_map h)).2
  have ha := ValuesLoader.tc_map hp hat hc hf rfl rfl
  have hq : ¬ (tg.val = 0 ∨ tg.val = 2) := by omega
  simp only [ha, ValuesLoader.tcMapAddress, hq, ↓reduceIte] at hM
  obtain ⟨-, -, -, hqm, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
  obtain ⟨h0, hR, hb, hsw⟩ := bias_desc hM hqm
  obtain ⟨-, -, hlo, hhi⟩ := TensorCopy.writeLoc_b128_64 h0 hR hb hsw hw
  have hc2 := c.isLt
  have hdoff : doff = ((166912 + 32768 * st.val + 16384 * c.val : Nat) : Int) := by
    rcases hgrp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hd0 h2, h1]; push_cast; ring
    · rw [hd1 h2, h1]; push_cast; ring
  rw [hbase, hdoff, bias_addr hp _ (by omega) (by omega)] at hlo hhi
  simp only [Int.toNat_natCast] at hlo hhi
  rw [hcnt]
  omega

end BoxProof

/-- The asynchronous write of a tensor load is finished at an acquire poll observing its
notification. -/
theorem load_finished (hX : Consistent L kernel Assumptions.all m X) {g k pc al : Nat}
    {sp : TensorCopy.Spec} {x y z : Nat} {F : Loc} {w : EvId} {pcw par : Nat}
    {sc : MbarScope} (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = F)
    (hwe : X.get w = some ⟨pcw, .wait F par true true sc⟩)
    (hU : MBarrier.UpdateBeforeWait (X.objects F) (.async (g, k) (.notify .load)) (.thread w))
    (hsame : SameCta L g w.1) :
    AsyncFinished L X (g, k) (.write (.load x y z)) w := by
  obtain ⟨ii, jj, r, w', phase, hrec, hid, -⟩ := id hU
  have hpres := object_record_present hX.tma (List.mem_of_getElem? hrec)
  rw [hid] at hpres
  obtain ⟨o, ho, hno⟩ := id hpres
  obtain ⟨⟨addr, pco, hio⟩, -⟩ := hX.tensor _ o ho
  have hos : o.spec = sp := by
    rw [hget] at hio
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hio
    exact hio.2.2.symm
  exact .inr ⟨sc, ⟨_, _, ⟨rfl, o, addr, ho, ⟨pco, hio⟩, by rw [hos, hm], hno⟩,
    ⟨⟨pcw, par, hwe⟩, hU⟩⟩, ScopesMeet.of_sameCta hsame⟩


/-- **The Bias readers** (change request CR-7.L12): every softmax lane of a stage observes, at
its `n`-th successful Bias-full poll, the tensor copies of use `n` (`obs`: the lanes poll in step
with the ring, which lane 0's release gates); and a softmax lane's Bias read is followed by a
`fence.proxy.async.shared::cta` of the lane that happens before lane 0's Bias-empty release of the
read's use, when lane 0 has made that release (`fence`: the read, the fence and the stage barrier
`barSoft st` that lane 0 passes before its arrival). -/
structure BiasReaders (L : Launch) (X : Execution) : Prop where
  obs : ∀ {h n g j pcj al} {sp : TensorCopy.Spec} {st : Fin 2}, h < L.threads → IsSoft L h →
    softStage L h = st.val → n < okPolls ((Mb.biasFull st).loc L (cta L h)) (X.tr h) →
    cta L g = cta L h → At X g j ⟨pcj, .tensorIssue al sp⟩ →
    sp.mbar = (Mb.biasFull st).loc L (cta L h) → issues L X g j (.biasFull st) / 2 = n →
    MBarrier.UpdateBeforeWait (X.objects ((Mb.biasFull st).loc L (cta L h)))
      (.async (g, j) (.notify .load))
      (.thread (h, Poll.nth X ((Mb.biasFull st).loc L (cta L h)) h n))
  fence : ∀ {h i pc a bs} {st : Fin 2}, h < L.threads → IsSoft L h → softStage L h = st.val →
    At X h i ⟨pc, .rd a bs⟩ → BiasRdAt L h a →
    polls L X h i (.biasFull st) - 1 < arrivals ((Mb.biasEmpty st).loc L (cta L h))
      (X.tr (Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩)) →
    ∃ f, i < f ∧ X.IsProxyFence (h, f) (.async (some (.shared .cta))) none ∧
      baseCausality L X (h, f) (Unit.it X ((Mb.biasEmpty st).loc L (cta L h))
        (Protocol.biasLane L (cta L h) st.val) ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
        (polls L X h i (.biasFull st) - 1))

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht hspin

omit hp hspin in
/-- A Bias tensor copy is the election winner of warp 14's. -/
theorem bias_lane {g k pc al : Nat} {sp : TensorCopy.Spec} {st : Fin 2} (hg : g < L.threads)
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g)) :
    g = Protocol.elLane L X (cta L g) 14 := by
  have hgw := Protocol.elected_lane hX ht hg hget (congrArg some hm : namedMbar
    (Kind.tensorIssue al sp) = _) rfl nofun
  obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg hget rfl
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Protocol.Mb.loc_inj hb'
  have hw14 : warp L g = 14 := hcp
  rw [hw14] at hgw
  exact hgw

omit hX ht hspin in
theorem biasLane_facts {c st : Nat} (hc : c < L.grid) (hst : st < 2) (a : Fin 4) :
    Protocol.biasLane L c st a < L.threads ∧ cta L (Protocol.biasLane L c st a) = c := by
  have hb : L.block = 512 := hp.block
  have ha := a.isLt
  simp only [Protocol.biasLane, cta, hb]
  refine ⟨?_, by omega⟩
  have : L.threads = L.grid * L.block := rfl
  rw [this, hb]
  have : c + 1 ≤ L.grid := hc
  nlinarith

omit hp hspin in
/-- Warp 14 has made `n / 2 + 1` successful Bias-empty polls before its `n`-th Bias copy. -/
theorem empty_before_issue {g k pc al : Nat} {sp : TensorCopy.Spec} {st : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g)) :
    issues L X g k (.biasFull st) / 2 + 1 ≤
      okPolls ((Mb.biasEmpty st).loc L (cta L g)) ((X.tr g).take k) := by
  have hg := Frame.lt_of_get hX hget
  have hca := ht.ld.copy_after hg hget rfl hm
  simp only [Mb.copiesPerArrive] at hca
  have ha1 : issues L X g k (.biasFull st) / 2 + 1 ≤ arrs L X g k (.biasFull st) := by omega
  unfold arrs pre arrivals at ha1
  obtain ⟨ka, ⟨pca, kda⟩, hka, hea, hpa, hcnt⟩ :=
    V5.Core.exists_nthEv (X := X) (g := g) (n := issues L X g k (.biasFull st) / 2) ha1
  cases kda <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true] at hpa
  rename_i ml tx cnt rel scc
  have hml : ml = (Mb.biasFull st).loc L (cta L g) := of_decide_eq_true hpa
  subst hml
  have := ht.ld.bias_gate hg hea rfl
  unfold arrs pre arrivals polls at this
  unfold okPolls pre at this
  have hmono := take_mono (X.tr g) (okPoll ((Mb.biasEmpty st).loc L (cta L g))) hka.le
  unfold okPolls
  omega

/-- **Two Bias copies of a stage in different uses are ordered at a byte**: the earlier use's
copy is observed by lane 0 of the stage's first softmax warp, which releases the stage to
warp 14's Bias-empty poll before the later use's copy. -/
theorem bias_cross {g k k' pc pc' al al' x y z x' y' z' : Nat} {l : Loc}
    {sp sp' : TensorCopy.Spec} {st : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hget' : At X g k' ⟨pc', .tensorIssue al' sp'⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) (hw' : TensorCopy.writeLoc sp' x' y' z' = some l)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g))
    (hm' : sp'.mbar = (Mb.biasFull st).loc L (cta L g))
    (hlt : issues L X g k (.biasFull st) / 2 < issues L X g k' (.biasFull st) / 2) :
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
      (.async (g, k') (.write (.load x' y' z'))) := by
  have hg := Frame.lt_of_get hX hget
  have hcg : cta L g < L.grid := Protocol.RingsTmem.cta_lt hg
  have hgl : g = Protocol.elLane L X (cta L g) 14 := bias_lane hX ht hg hget hm
  -- warp 14's Bias-empty polls before the later copy
  have hca := ht.ld.copy_after hg hget' rfl hm'
  simp only [Mb.copiesPerArrive] at hca
  have ha1 : issues L X g k' (.biasFull st) / 2 + 1 ≤ arrs L X g k' (.biasFull st) := by omega
  unfold arrs pre arrivals at ha1
  obtain ⟨ka, ⟨pca, kda⟩, hka, hea, hpa, hcnt⟩ :=
    V5.Core.exists_nthEv (X := X) (g := g) (n := issues L X g k' (.biasFull st) / 2) ha1
  have hpE : issues L X g k' (.biasFull st) / 2 + 1 ≤ polls L X g ka (.biasEmpty st) := by
    cases kda <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true] at hpa
    rename_i ml tx cnt rel scc
    have hml : ml = (Mb.biasFull st).loc L (cta L g) := of_decide_eq_true hpa
    subst hml
    have := ht.ld.bias_gate hg hea rfl
    unfold arrs pre arrivals at this
    omega
  have hpE' : issues L X g k (.biasFull st) / 2 + 2 ≤
      okPolls ((Mb.biasEmpty st).loc L (cta L g)) ((X.tr g).take k') := by
    have hmono := take_mono (X.tr g) (okPoll ((Mb.biasEmpty st).loc L (cta L g))) hka.le
    unfold polls pre okPolls at hpE
    unfold okPolls
    omega
  generalize hnd : issues L X g k (.biasFull st) = n at hpE' hlt
  have hnk : issues L X g k (.biasFull st) = n := hnd
  have hst := st.isLt
  let R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L g)
  have hRF : R.F = (Mb.biasFull st).loc L (cta L g) := rfl
  have hRE : R.E = (Mb.biasEmpty st).loc L (cta L g) := rfl
  have hRP : R.prod 0 = g := hgl.symm
  have hRC : R.cons 0 = Protocol.biasLane L (cta L g) st.val 0 := rfl
  obtain ⟨hyl, hyc⟩ := biasLane_facts hp hcg hst 0
  -- warp 14's poll `n / 2 + 1` of Bias-empty observes lane 0's release of use `n / 2`
  have hlenE : n / 2 + 1 < okPolls R.E (X.tr (R.prod 0)) := by
    rw [hRE, hRP]
    have := take_mono (X.tr g) (okPoll ((Mb.biasEmpty st).loc L (cta L g)))
      (show k' ≤ (X.tr g).length from (List.getElem?_eq_some_iff.mp hget').1.le)
    rw [List.take_length] at this
    unfold okPolls at hpE' ⊢
    omega
  obtain ⟨hSE, hUE⟩ := R.empty_observes hX (a := 0) hlenE 0
  obtain ⟨i, hcm, hil, hFi⟩ := R.polE _ hSE
  obtain ⟨-, ⟨pcx, scx, hxe⟩, -⟩ := (Protocol.biasEmptyObj hp hX ht st (cta L g)).S_rec hSE
  have hcmx : R.cm 0 (n / 2) = Unit.it X ((Mb.biasEmpty st).loc L (cta L g))
      (Protocol.biasLane L (cta L g) st.val) 0 (n / 2) := rfl
  -- lane 0's poll `n / 2` of Bias-full observes the copy
  have hlenF : n / 2 < okPolls R.F (X.tr (R.cons 0)) := by
    have hil' : i ≤ (X.tr (R.cons 0)).length := hil.le
    have := take_mono (X.tr (R.cons 0)) (okPoll R.F) hil'
    rw [List.take_length] at this
    unfold okPolls at hFi ⊢
    simp only at hFi
    omega
  obtain ⟨-, hUF⟩ := R.full_observes hX (b := 0) hlenF ⟨n % 2 + 1, by omega⟩
  -- the copy is item `n % 2 + 1` of use `n / 2`
  have hop : TmaUnits.op X ((Mb.biasFull st).loc L (cta L g)) (Protocol.elLane L X (cta L g) 14)
      2 ⟨n % 2 + 1, by omega⟩ (n / 2) = (g, k) := by
    simp only [TmaUnits.op, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [← hgl]
    have := nthEv_eq (p := issuesTo ((Mb.biasFull st).loc L (cta L g))) hget (by
      simp [issuesTo, hm])
    rw [← this]
    congr 1
    rw [show 2 * (n / 2) + n % 2 = n by omega, ← hnk]
    rfl
  have hit : R.itF ⟨n % 2 + 1, by omega⟩ (n / 2) = .async (g, k) (.notify .load) := by
    change TmaUnits.it X ((Mb.biasFull st).loc L (cta L g)) (Protocol.elLane L X (cta L g) 14) 2
      ⟨n % 2 + 1, by omega⟩ (n / 2) = _
    simp [TmaUnits.it, hop]
  rw [hit] at hUF
  -- lane 0's Bias-full poll
  obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hlenF
  have hacq : acq = true :=
    (ht.ring.wait (b := .biasFull st) hyl hwe (by rw [hyc]; rfl)).2.1
  subst hacq
  have hsame : SameCta L g (R.cons 0) := ⟨hg, hyl, hyc.symm⟩
  have hAF := load_finished (x := x) (y := y) (z := z) hX hget hm hwe hUF hsame
  -- warp 14's Bias-empty poll
  obtain ⟨pcp, parp, acqp, scp, hwp, -⟩ := Poll.nth_spec hlenE
  have hacqp : acqp = true := by
    rw [hRP] at hwp
    exact (ht.ring.wait (b := .biasEmpty st) hg hwp rfl).2.1
  subst hacqp
  have hFi' : n / 2 + 1 ≤ okPolls R.F ((X.tr (R.cons 0)).take i) := hFi
  have hlt1 := Poll.nth_lt hFi'
  have hlt2 : Poll.nth X R.E (R.prod 0) (n / 2 + 1) < k' := by
    rw [hRP]
    exact Poll.nth_lt (by rw [hRE]; omega)
  have hxe' : X.get (R.cons 0, i) = some ⟨pcx, .arrive R.E 0 1 true scx⟩ := by
    rw [← hcm, hcmx]; exact hxe
  have hbase : baseCausality L X (R.cons 0, Poll.nth X R.F (R.cons 0) (n / 2)) (g, k') := by
    have hUE' : MBarrier.UpdateBeforeWait (X.objects R.E) (.thread (R.cons 0, i))
        (.thread (R.prod 0, Poll.nth X R.E (R.prod 0) (n / 2 + 1))) := by
      have : R.note 0 (n / 2) = .thread (R.cm 0 (n / 2)) := rfl
      rw [this, hcm] at hUE
      exact hUE
    refine Staging.baseCausality_of_handoff (x := (R.cons 0, i)) (m := R.E) (rs := scx)
      (as := scp) ⟨0, 1, pcx, hxe'⟩ ⟨⟨pcp, parp, hwp⟩, hUE'⟩ ?_ ⟨rfl, hlt1.le⟩
      ⟨hRP, hlt2, (List.getElem?_eq_some_iff.mp hget').1⟩
    exact ScopesMeet.of_sameCta ⟨hyl, by rw [hRP]; exact hg, by rw [hRP]; exact hyc⟩
  exact ⟨.inl ⟨hg, hg, rfl⟩, .direct ⟨Protocol.cover_load hget hw, Protocol.cover_load hget' hw',
    .inl ⟨_, hAF, hbase⟩⟩⟩

/-- **Two Bias tensor-load bytes of one byte are ordered** (`LoadOrdersRest.bias_tma`), given
the Bias boxes. -/
theorem bias_tma (hB : BiasBox L X) {g k pc al x y z g' k' pc' al' x' y' z' : Nat} {l : Loc}
    {sp sp' : TensorCopy.Spec} {st st' : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hget' : At X g' k' ⟨pc', .tensorIssue al' sp'⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) (hw' : TensorCopy.writeLoc sp' x' y' z' = some l)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g))
    (hm' : sp'.mbar = (Mb.biasFull st').loc L (cta L g'))
    (hne : (AsyncCopy.Ref.async (g, k) (.write (.load x y z)) : AsyncCopy.Ref) ≠
      .async (g', k') (.write (.load x' y' z'))) :
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (g', k') (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async (g', k') (.write (.load x' y' z')))
        (.async (g, k) (.write (.load x y z))) := by
  have hg := Frame.lt_of_get hX hget
  have hg' := Frame.lt_of_get hX hget'
  have hcc : cta L g = cta L g' :=
    (ht.ld.tma_cta hg hget hw).symm.trans (ht.ld.tma_cta hg' hget' hw')
  have hgg : g = g' := by
    rw [bias_lane hX ht hg hget hm, bias_lane hX ht hg' hget' hm', hcc]
  subst hgg
  have h1 := hB hg hget hm hw
  have h2 := hB hg hget' hm' hw'
  have hs1 := st.isLt
  have hs2 := st'.isLt
  have hm2 := Nat.mod_lt (issues L X g k (.biasFull st)) (show 0 < 2 by decide)
  have hm2' := Nat.mod_lt (issues L X g k' (.biasFull st')) (show 0 < 2 by decide)
  have hst : st = st' := Fin.ext (by omega)
  subst hst
  have hbox : issues L X g k (.biasFull st) % 2 = issues L X g k' (.biasFull st) % 2 := by omega
  rcases Nat.lt_trichotomy (issues L X g k (.biasFull st) / 2)
      (issues L X g k' (.biasFull st) / 2) with h | h | h
  · exact .inl (bias_cross hp hX ht hspin hget hget' hw hw' hm hm' h)
  · exfalso
    have hnn : issues L X g k (.biasFull st) = issues L X g k' (.biasFull st) := by omega
    have hkk : k = k' := nthEv_unique (p := issuesTo ((Mb.biasFull st).loc L (cta L g))) hget
      (by simp [issuesTo, hm]) hget' (by simp [issuesTo, hm']) hnn
    subst hkk
    have hee : (some ⟨pc, .tensorIssue al sp⟩ : Option Event) =
        some ⟨pc', .tensorIssue al' sp'⟩ := hget.symm.trans hget'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hee
    obtain ⟨-, -, rfl⟩ := hee
    obtain ⟨rfl, rfl, rfl⟩ := Protocol.writeLoc_inj hw hw'
    exact hne rfl
  · exact .inr (bias_cross hp hX ht hspin hget' hget hw' hw hm' hm h)

/-- **A Bias copy's byte and a softmax lane's Bias read of it are ordered**
(`LoadOrdersRest.bias_rd`), given the Bias readers' facts: a copy of an earlier use is observed
by the lane's poll of that use; a copy of a later use follows the read's proxy fence, lane 0's
release and warp 14's Bias-empty poll. -/
theorem bias_rd (hB : BiasBox L X) (hR : BiasReaders L X) {g k pc al x y z h i pc' : Nat}
    {a : Acc} {bs : List (Option Byte)} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g)) (hs : IsSoft L h)
    (hr : At X h i ⟨pc', .rd a bs⟩) (hb : BiasRdAt L h a) (hc : a.Covers l) :
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) ∨
      modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z))) := by
  have hg := Frame.lt_of_get hX hget
  have hh := Frame.lt_of_get hX hr
  have hcg : cta L g < L.grid := Protocol.RingsTmem.cta_lt hg
  -- the CTA and the stage
  have hlc : l.cta = cta L g := ht.ld.tma_cta hg hget hw
  have hcov := hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb' := hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hcc : cta L h = cta L g := by rw [← hb3, ← c2, hlc]
  have hbox := hB hg hget hm hw
  have hss := Protocol.softStage_lt hs
  have hst' := st.isLt
  have hm2 := Nat.mod_lt (issues L X g k (.biasFull st)) (show 0 < 2 by decide)
  have hst : softStage L h = st.val := by omega
  have hls : l.space = .shared := c1 ▸ hb2
  -- the read's use
  obtain ⟨st'', hcont, hlt''⟩ := ht.soft.bias_rd hh hs hr rfl hb2
  have hst'' : st'' = st := by
    obtain ⟨-, -, d1, d2⟩ := Protocol.contains_bounds (r := .bias st'') (fun h => by cases h) hcont
    simp only [Sh.base, Sh.size] at d1 d2
    have := st''.isLt
    exact Fin.ext (by omega)
  subst hst''
  have hr1 : 1 ≤ polls L X h i (.biasFull st'') := by omega
  have hmF : sp.mbar = (Mb.biasFull st'').loc L (cta L h) := by rw [hm, hcc]
  have hFle := take_mono (X.tr h) (okPoll ((Mb.biasFull st'').loc L (cta L h)))
    (show i ≤ (X.tr h).length from (List.getElem?_eq_some_iff.mp hr).1.le)
  rw [List.take_length] at hFle
  rcases Nat.lt_or_ge (issues L X g k (.biasFull st'') / 2) (polls L X h i (.biasFull st''))
    with hlt | hge
  · -- the copy's use is the read's or earlier: the lane's poll of that use observes it
    left
    have hpi : issues L X g k (.biasFull st'') / 2 + 1 ≤
        okPolls ((Mb.biasFull st'').loc L (cta L h)) ((X.tr h).take i) := hlt
    have hn : issues L X g k (.biasFull st'') / 2 <
        okPolls ((Mb.biasFull st'').loc L (cta L h)) (X.tr h) := by
      unfold okPolls at hpi ⊢; omega
    have hU := hR.obs hh hs hst hn hcc.symm hget hmF rfl
    obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hn
    have hacq : acq = true := (ht.ring.wait (b := .biasFull st'') hh hwe rfl).2.1
    subst hacq
    have hAF := load_finished (x := x) (y := y) (z := z) hX hget hmF hwe hU ⟨hg, hh, hcc.symm⟩
    have hlt' := Poll.nth_lt hpi
    exact ⟨Protocol.cover_load hget hw, _, hAF, .inl (.single (.inl
      (po_of_source_not_access rfl hlt' (Protocol.lt_len_of_at hr) (by simp [hwe, Event.acc]))))⟩
  · -- the copy's use is later: the read's fence, lane 0's release, warp 14's poll, the copy
    right
    have hgl : g = Protocol.elLane L X (cta L g) 14 := bias_lane hX ht hg hget hm
    let R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st'' (cta L g)
    have hRE : R.E = (Mb.biasEmpty st'').loc L (cta L g) := rfl
    have hRP : R.prod 0 = g := hgl.symm
    let b : Fin 4 := ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
    have hEk := empty_before_issue hX ht hget hm
    set r := polls L X h i (.biasFull st'') with hrdef
    have hlenE : r - 1 + 1 < okPolls R.E (X.tr (R.prod 0)) := by
      rw [hRE, hRP]
      have := take_mono (X.tr g) (okPoll ((Mb.biasEmpty st'').loc L (cta L g)))
        (show k ≤ (X.tr g).length from (List.getElem?_eq_some_iff.mp hget).1.le)
      rw [List.take_length] at this
      unfold okPolls at hEk ⊢
      omega
    obtain ⟨hSE, hUE⟩ := R.empty_observes hX (a := 0) hlenE b
    obtain ⟨-, ⟨pcx, scx, hxe⟩, -⟩ := (Protocol.biasEmptyObj hp hX ht st'' (cta L g)).S_rec hSE
    have harr := Protocol.unit_count (Protocol.biasEmptyObj hp hX ht st'' (cta L g)) hSE
    rw [← hcc] at harr
    obtain ⟨f, hif, hfence, hfb⟩ := hR.fence hh hs hst hr hb' (Nat.lt_of_succ_le harr)
    obtain ⟨pcp, parp, acqp, scp, hwp, -⟩ := Poll.nth_spec hlenE
    have hacqp : acqp = true := by
      rw [hRP] at hwp
      exact (ht.ring.wait (b := .biasEmpty st'') hg hwp rfl).2.1
    subst hacqp
    have hlt2 : Poll.nth X R.E (R.prod 0) (r - 1 + 1) < k := by
      rw [hRP]
      exact Poll.nth_lt (by rw [hRE]; omega)
    obtain ⟨hyl, hyc⟩ := biasLane_facts hp hcg hst' b
    have hbase : baseCausality L X (Unit.it X ((Mb.biasEmpty st'').loc L (cta L g))
        (Protocol.biasLane L (cta L g) st''.val) b (r - 1)) (g, k) := by
      have hUE' : MBarrier.UpdateBeforeWait (X.objects R.E)
          (.thread (Unit.it X ((Mb.biasEmpty st'').loc L (cta L g))
            (Protocol.biasLane L (cta L g) st''.val) b (r - 1)))
          (.thread (R.prod 0, Poll.nth X R.E (R.prod 0) (r - 1 + 1))) := hUE
      refine Staging.baseCausality_of_handoff (m := R.E) (rs := scx) (as := scp)
        ⟨0, 1, pcx, hxe⟩ ⟨⟨pcp, parp, hwp⟩, hUE'⟩ ?_ ⟨rfl, le_rfl⟩
        ⟨hRP, hlt2, (List.getElem?_eq_some_iff.mp hget).1⟩
      exact ScopesMeet.of_sameCta ⟨hyl, by rw [hRP]; exact hg, by rw [hRP]; exact hyc⟩
    rw [hcc] at hfb
    have hpo : po X (h, i) (h, f) := po_of_not_access rfl hif
      (Protocol.lt_len_of_at (show X.get (h, f) = _ from hfence.choose_spec))
      (by rw [hfence.choose_spec]; rfl)
    refine ⟨Protocol.cover_load hget hw, .inl ⟨(h, f), _, none, hfence, hh,
      ⟨hls, ?_⟩, ⟨hh, hg, by simp only [cta] at hcc; rw [hcc]⟩, .single (.inl hpo),
      hfb.trans hbase⟩⟩
    rw [hlc]
    exact hcc.symm

/-- **`LoadOrdersRest.bias_tma`**, from the thread facts and the loader trace. -/
theorem biasTma (htr : Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st st' : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → At X g' k' ⟨pc', .tensorIssue al' sp'⟩ →
    TensorCopy.writeLoc sp x y z = some l → TensorCopy.writeLoc sp' x' y' z' = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → sp'.mbar = (Mb.biasFull st').loc L (cta L g') →
    (AsyncCopy.Ref.async (g, k) (.write (.load x y z)) : AsyncCopy.Ref) ≠
      .async (g', k') (.write (.load x' y' z')) →
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (g', k') (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async (g', k') (.write (.load x' y' z')))
        (.async (g, k) (.write (.load x y z))) :=
  fun hget hget' hw hw' hm hm' hne =>
    bias_tma hp hX ht hspin (biasBox hp hX htr ht.ring) hget hget' hw hw' hm hm' hne

omit hspin in
/-- **`BiasReaders.fence`**, from the softmax lanes' stage-barrier ledger (`Fence.sj`) and the
stage barrier's generations. -/
theorem biasReaders_fence (htr : Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i pc a bs} {st : Fin 2}, h < L.threads → IsSoft L h → softStage L h = st.val →
    At X h i ⟨pc, .rd a bs⟩ → BiasRdAt L h a →
    polls L X h i (.biasFull st) - 1 < arrivals ((Mb.biasEmpty st).loc L (cta L h))
      (X.tr (Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩)) →
    ∃ f, i < f ∧ X.IsProxyFence (h, f) (.async (some (.shared .cta))) none ∧
      baseCausality L X (h, f) (Unit.it X ((Mb.biasEmpty st).loc L (cta L h))
        (Protocol.biasLane L (cta L h) st.val) ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
        (polls L X h i (.biasFull st) - 1)) :=
  fun hh hs hst hr hb harr => Fence.fence_of hp hX ht htr hh hs hst hr hb harr

/-- **`LoadOrdersRest.bias_rd`**, from the thread facts, the loader trace and the Bias readers'
facts (`BiasReaders`, CR-7.L12). -/
theorem biasRd (htr : Frame.Tracked (Thread.ctl p L) X) (hR : BiasReaders L X) :
    ∀ {g k pc al sp x y z h i pc' a bs l} {st : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → IsSoft L h → At X h i ⟨pc', .rd a bs⟩ →
    BiasRdAt L h a → a.Covers l →
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) ∨
      modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z))) :=
  fun hget hw hm hs hr hb hc =>
    bias_rd hp hX ht hspin (biasBox hp hX htr ht.ring) hR hget hw hm hs hr hb hc

/-- **The Bias readers' facts** (CR-7.L12), from the softmax lanes' traces and the Bias ring. -/
theorem biasReaders (htr : Frame.Tracked (Thread.ctl p L) X) : BiasReaders L X :=
  ⟨fun hh hs hst hn hgc hget hm hiss => Obs.obs_of hp hX ht htr hspin hh hs hst hn hgc hget hm hiss,
    biasReaders_fence hp hX ht htr⟩

/-- **`LoadOrdersRest.bias_rd`**, from the thread facts and the traces alone. -/
theorem biasRd' (htr : Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc al sp x y z h i pc' a bs l} {st : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → IsSoft L h → At X h i ⟨pc', .rd a bs⟩ →
    BiasRdAt L h a → a.Covers l →
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) ∨
      modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z))) :=
  biasRd hp hX ht hspin htr (biasReaders hp hX ht hspin htr)

end

end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Glob
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A read of an output-warp scan state that holds the reference values is a cu_q word.** -/
theorem epi_core (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hev : Epilogue.Ev p L g d ⟨pc, .rd a bs⟩) : InWord p a := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  cases hs : d.site with
  | word k' =>
    simp only [Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    simp only [TraceScan.Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', -, hL, hrd⟩ := hF
    refine ⟨rfl, .inl ⟨_, TraceScan.reqN_le hp hl hrd, ?_⟩⟩
    simp only [Epilogue.wordAcc]
    rw [TraceScan.rdAddr_eq hp hs hR' hL hrd]
  | q0 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, TraceScan.ChosenVals p (g / L.block) R bal d
        ns nv := by
      simp only [TraceScan.Fits, hs] at hF
      exact hF
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    simp only [Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    refine ⟨rfl, .inl ⟨i, by omega, ?_⟩⟩
    simp only [Epilogue.wordAcc]
    rw [show (Epilogue.rdAddr p L g d).toNat = p.cuQBase + 4 * i by
      simp only [Epilogue.rdAddr, hs, hi]
      exact TraceScan.addrS_toNat0 hp (by omega)]
  | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, TraceScan.ChosenVals p (g / L.block) R bal d
        ns nv := by
      simp only [TraceScan.Fits, hs] at hF
      obtain ⟨R, bal, h, -⟩ := hF
      exact ⟨R, bal, h⟩
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    simp only [Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    refine ⟨rfl, .inl ⟨i + 1, hib, ?_⟩⟩
    simp only [Epilogue.wordAcc]
    rw [show (Epilogue.rdAddr p L g d).toNat = p.cuQBase + 4 * (i + 1) by
      simp only [Epilogue.rdAddr, hs, hi]
      exact TraceScan.addrS_toNat4 hp hib]
  | _ =>
    exfalso
    simp only [Epilogue.Ev, hs] at hev
    first
      | (obtain ⟨_, _, _, h⟩ := hev; cases h)
      | (obtain ⟨_, _, h⟩ := hev; cases h)
      | (obtain ⟨_, h⟩ := hev; cases h)
      | cases hev

/-- **The output warp's global reads are cu_q words.** -/
theorem epi_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) {g k : Nat} {d : Epilogue.D}
    (hg : g < L.threads) (hepi : Role.ofWarp (Thread.warp L g) = .epilogue)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) :
    InWord p a := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hF := TraceScan.inv hp hX (Local.inputWords hp hX) Facts.follows_epi hg hepi k d hk.le hσ
    hk (hrb g k)
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact epi_core hp hF (Epilogue.shape hp hat hc hf)

/-- **A correction lane's global reads are cu_q or used-K words.** -/
theorem corr_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) {g k : Nat}
    {d : Correction.Control.D} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .global) : InWord p a := by
  have hI := Local.inputWords hp hX
  have hK : TraceScan.Corr.InputWordsK p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hev, hEvE, -⟩ := TraceScan.Corr.cfits_at hp hX hI hK Facts.follows_corr hg hr hσ
    (hrb g k) he hub
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  rcases d with ⟨site, v, kk⟩
  cases site with
  | word k' =>
    obtain ⟨nv', hFit, -⟩ := TraceScan.Corr.pass_pos hF rfl rfl rfl
    exact epi_core hp hFit hEvE
  | q0 =>
    obtain ⟨nv', hFit, -⟩ := TraceScan.Corr.pass_pos hF rfl rfl rfl
    exact epi_core hp hFit hEvE
  | q1 =>
    obtain ⟨nv', hFit, -⟩ := TraceScan.Corr.pass_pos hF rfl rfl rfl
    exact epi_core hp hFit hEvE
  | uk =>
    obtain ⟨nv', hFit, -⟩ := TraceScan.Corr.pass_pos hF rfl rfl rfl
    obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := TraceScan.Corr.mid_words hp rfl hFit
    have ha := TraceScan.Corr.ukAddr_eq (g := g) hp (by omega) rfl (hch.trans hi)
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hin hc hf hub (.inr (.inr (.inr rfl)))
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    refine ⟨rfl, .inr (.inl ⟨i, by omega, ?_⟩)⟩
    simp only [globalLoc]
    rw [ha]
  | rscale st =>
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_stat hp hat hin hc hf hub (st := st) (.inl rfl)
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    simp [Iface.statLoc] at hsp
  | fsum st =>
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_stat hp hat hin hc hf hub (st := st) (.inr (.inl rfl))
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    simp [Iface.statLoc] at hsp
  | fmax st =>
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_stat hp hat hin hc hf hub (st := st) (.inr (.inr rfl))
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    simp [Iface.statLoc] at hsp
  | _ =>
    exfalso
    simp [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev

/-- **A softmax lane's global reads are cu_q or used-K words.** -/
theorem soft_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) {g k : Nat}
    {d : Softmax.Control.D} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .global) : InWord p a := by
  have hI := Local.inputWords hp hX
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hevS, -⟩ := TraceSoft.fits_at hp hX hI Facts.follows_soft hg hr hσ (hrb g k) he hub
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hR := TraceSoft.rd_ev hat hin.1 hc hf
  have hpc := EventFrame.fires_source_pc hf
  have hsite := read_site_global hX he hsp
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | word k' => exact epi_core hp hF (hR.1 (.inl ⟨k', rfl⟩))
  | q0 => exact epi_core hp hF (hR.1 (.inr (.inl rfl)))
  | q1 => exact epi_core hp hF (hR.1 (.inr (.inr rfl)))
  | uk =>
    rcases hR.2 rfl with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    simp only [TraceScan.Fits, TraceSoft.toE, TraceSoft.siteE] at hF
    obtain ⟨R, bal, hC, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    have hidx : (TraceSoft.ukAddr p ⟨.uk, v, kk, acc⟩).toNat = p.usedKBase + 4 * i :=
      TraceSoft.ukAddr_toNat hp (by omega) hi
    refine ⟨rfl, .inr (.inl ⟨i, by omega, ?_⟩)⟩
    simp only [Epilogue.wordAcc, hidx]
  | bld b c =>
    exfalso
    change pc = (Softmax.Site.bld b c).pc at hpc
    rw [hpc] at hsite
    revert hsite
    cases b <;> fin_cases c <;> decide
  | _ =>
    exfalso
    simp [Softmax.Control.Ev, Softmax.tcLdOrUb] at hevS

/-- **The MMA lane's global reads are cu_q or used-K words.** -/
theorem mma_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) {g k : Nat}
    {d : (Thread.roleCtl p L g .mma).D} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)))
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .global) : InWord p a := by
  have hI := Local.inputWords hp hX
  have hU : TraceScanMma.UsedKWords p X := fun g k pc b bs hb he =>
    Local.usedKWords hp hX g k pc b bs hb he
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hinv := TraceScanMma.inv (X := X) (S := Facts.schedS p L X) hp hX hI hU
    Facts.follows_mma hg hr
    k d hk.le hσ
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hpc := EventFrame.fires_source_pc hf
  have hsite := read_site_global hX he hsp
  rcases d with s | ⟨u, d⟩
  · exfalso
    have hx : s.exit = none := by
      cases s <;> first | rfl | exact absurd hσ (fun h => TraceMma.not_enter hk.le h)
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ <;>
      cases h
  obtain ⟨k0, -, hM⟩ := hinv
  obtain ⟨hMF, -, -⟩ := hM hk (hrb g k)
  have hev : Mma.Ev p L g d ⟨pc, .rd a bs⟩ := Mma.shape hp hat hc hf
  obtain ⟨site, v⟩ := d
  have hF : ∀ (h : Mma.Site.early site = false), ∃ ns' nv,
      TraceScan.Fits p L g (TraceScanMma.pi ⟨site, v⟩) ns' nv := by
    intro h
    simp only [TraceScanMma.MFits, h, Bool.false_eq_true, ↓reduceIte] at hMF
    obtain ⟨ns', -, hF, -⟩ := hMF
    exact ⟨_, _, hF⟩
  cases site with
  | word k' =>
    obtain ⟨ns', nv, hF⟩ := hF rfl
    refine epi_core (pc := pc) (bs := bs) hp hF ?_
    simp only [Mma.Ev] at hev
    simp only [Epilogue.Ev, TraceScanMma.pi_site, TraceScanMma.piS]
    rw [← TraceScanMma.wordAddr_eq (d := ⟨.word k', v⟩) rfl]
    exact hev
  | q0 =>
    obtain ⟨ns', nv, hF⟩ := hF rfl
    refine epi_core (pc := pc) (bs := bs) hp hF ?_
    simp only [Mma.Ev] at hev
    simp only [Epilogue.Ev, TraceScanMma.pi_site, TraceScanMma.piS]
    rw [← TraceScanMma.reqAddr_q0 (d := ⟨.q0, v⟩) rfl]
    exact hev
  | q1 =>
    obtain ⟨ns', nv, hF⟩ := hF rfl
    refine epi_core (pc := pc) (bs := bs) hp hF ?_
    simp only [Mma.Ev] at hev
    simp only [Epilogue.Ev, TraceScanMma.pi_site, TraceScanMma.piS]
    rw [← TraceScanMma.reqAddr_q1 (d := ⟨.q1, v⟩) rfl]
    exact hev
  | uk =>
    obtain ⟨ns', nv, hF⟩ := hF rfl
    simp only [TraceScan.Fits, TraceScanMma.pi_site, TraceScanMma.piS] at hF
    obtain ⟨R, bal, hC, -, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    have hch : Mma.chosen v.sc = W i := hi
    simp only [Mma.Ev] at hev
    rcases hev with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    have haddr : (Mma.reqAddr p v .uk).toNat = p.usedKBase + 4 * i := by
      have e1 : Mma.reqAddr p v .uk = truncBits 64 (Mma.vbits (Mma.addrS p.usedKBase
          (Mma.chosen v.sc))) + BitVec.ofInt 64 0 := rfl
      rw [e1, hch]
      exact TraceScanMma.addrK_toNat hp (by omega)
    refine ⟨rfl, .inr (.inl ⟨i, by omega, ?_⟩)⟩
    simp only [Mma.wordAcc, haddr]
  | ldAlloc =>
    exfalso
    change pc = Mma.Site.pc .ldAlloc at hpc
    rw [hpc] at hsite
    revert hsite
    decide
  | _ =>
    exfalso
    simp [Mma.Ev] at hev

/-- **The loader warps' global reads are input words** (the cu_q, used-K and page-table words of
the loaders' scan and page walk; open: the loader's scan ledger `Facts.LdLedgers` and the
page-table row invariants of `Ref/LoaderLedger.lean`). -/
@[expose] def LdWordReads (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a bs}, g < L.threads → (Iface.warp L g = 14 ∨ Iface.warp L g = 15) →
    Iface.At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .global → InWord p a

/-- **Every generic global read is of an input word.** -/
theorem word_reads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) (hld : LdWordReads p L X)
    {g k pc : Nat} {a : Acc} {bs : List (Option Byte)} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hsp : a.loc.space = .global) : InWord p a := by
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  generalize hr : Role.ofWarp (Thread.warp L g) = r
  rcases Thread.role_at hp hX htr he hub hr with ⟨s, hs⟩ | ⟨d, hd⟩
  · exfalso
    rcases TraceStart.start_kind hp hX hg he hub ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  · cases r with
    | softmax => exact soft_word hp hX hrb hg hr hd he hsp
    | correction => exact corr_word hp hX hrb hg hr hd he hsp
    | mma => exact mma_word hp hX hrb hg hr hd he hsp
    | epilogue => exact epi_word hp hX hrb hg hr hd he
    | loader b =>
      refine hld hg ?_ he hsp
      have := Facts.ld_of hr
      change Thread.warp L g = 14 ∨ Thread.warp L g = 15
      cases b <;> simp_all
    | stub e => exact (Facts.stub_of hp hr).elim

end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Glob

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
open PTX PTX.V5 Iface AsyncCopy
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`GlobalReads`** from the roles' read sites, given the scheduled collective values (`hrb`,
`Facts.sched_core`) and the loaders' word reads (`Glob.LdWordReads`). -/
theorem globalReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) (hld : Glob.LdWordReads p L X) :
    GlobalReads p L X := by
  intro g k pc a bs l hg he hsp hc
  obtain ⟨hsz, h⟩ := Glob.word_reads hp hX htr hrb hld hg he hsp
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rw [hsz] at c4
  rcases h with ⟨i, hi, hloc⟩ | ⟨i, hi, hloc⟩ | ⟨i, hi, q, hq, hloc⟩ <;>
    rw [hloc] at c1 c2 c3 c4 <;> simp only [globalLoc] at c1 c2 c3 c4
  · refine ⟨⟨p.cuQBase, 4 * (p.batch + 1)⟩, by simp [Params.inputRegions], c1, c2, ?_, ?_⟩ <;>
      dsimp only <;> omega
  · refine ⟨⟨p.usedKBase, 4 * p.batch⟩, by simp [Params.inputRegions], c1, c2, ?_, ?_⟩ <;>
      dsimp only <;> omega
  · have hs := (hp.pageTable i hi).1
    have h1 : i * p.pageTableStride + q < p.batch * p.pageTableStride := by
      have : i * p.pageTableStride + p.pageTableStride ≤ p.batch * p.pageTableStride := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      omega
    refine ⟨⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩, by simp [Params.inputRegions],
      c1, c2, by dsimp only; omega, ?_⟩
    dsimp only
    rw [Nat.mul_assoc]; omega

/-- **`OrderPremises.output_reads`** with the global reads discharged (premises: the scheduled
collective values and the loaders' word reads). -/
theorem output_reads' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hD : ∃ D, ValueFacts p L X (Thread.tileMap p L) D)
    (hrb : ∀ g k, RecvBefore L X (Facts.schedS p L X) g k) (hld : Glob.LdWordReads p L X)
    {r : AsyncCopy.Ref} {a : Acc} {l : Loc} (hi : X.Intent r a false) (hc : a.Covers l)
    (ho : p.oRegion.Contains l ∨ p.lseRegion.Contains l) : False :=
  output_reads hp hX ht htr hmem hD (globalReads hp hX htr hrb hld) hi hc ho

end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.KV
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.MbarRing PTX.AsyncCopy PTX.V5.Domain

noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`MmaRecv` from the loader ledgers** (the premise the facts layer already carries:
`Facts.sched_core` gives the scheduled collective values, `TraceScanMma.mmaRecv` the MMA lane's
broadcasts). -/
theorem mmaRecv_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hll : Facts.LdLedgers p L X) : TraceMma.MmaRecv L X := by
  obtain ⟨ht, hrb⟩ := Facts.sched_core hp hX hll
  exact TraceScanMma.mmaRecv hp hX ht (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) Facts.follows_mma hrb

/-! ## Per-slot ordinals of the MMA lane -/

section Mma
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : Frame.Tracked (ctl p L) X) (hrecv : TraceMma.MmaRecv L X)
include hp hX htr hrecv

/-- **The MMA lane's K/V slot ordinals at an MMA**: its successful polls of each K/V-full object
and its commits to each K/V-empty object are the round-robin shares of its totals. -/
theorem mma_slot {g k : Nat} {e : Event} (hg : g < L.threads) (hm : IsMma L g)
    (he : At X g k e) (hk : isMmaEv e = true) (x : Fin 3) :
    polls L X g k (.kvFull x) = Mma.ringCount (Tm.kvPolls L X g k) x.val ∧
      commits L X g k (.kvEmpty x) = Mma.ringCount (Tm.kvRels L X g k) x.val := by
  obtain ⟨hst, hk', hub⟩ := TraceMma.mmaEv_kind hk
  have hq := TraceMma.in_mma hp hX htr hg hm he hub hk'
  obtain ⟨d, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq he hub hst
  have hsum : Tm.kvPolls L X g k = polls L X g k (.kvFull 0) + polls L X g k (.kvFull 1) +
      polls L X g k (.kvFull 2) := rfl
  have hsumR : Tm.kvRels L X g k = commits L X g k (.kvEmpty 0) + commits L X g k (.kvEmpty 1) +
      commits L X g k (.kvEmpty 2) := rfl
  have key : ∀ r, TraceMma.RQ p L g d.site d.v
      (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) r true →
      polls L X g k (.kvFull x) = Mma.ringCount (Tm.kvPolls L X g k) x.val ∧
      commits L X g k (.kvEmpty x) = Mma.ringCount (Tm.kvRels L X g k) x.val := by
    intro r hR
    have hn := hR.1
    have ha : ∀ y : Fin 3, polls L X g k (.kvFull y) =
        Mma.ringCount (Mma.ringAcq d.site.ord r) y.val := by
      intro y
      rw [TraceMma.polls_cnt, hn.acq]
      exact TraceMma.acq_ring y.isLt
    have hc : ∀ y : Fin 3, commits L X g k (.kvEmpty y) =
        Mma.ringCount (Mma.ringRel d.site.ord r) y.val := by
      intro y
      rw [TraceMma.commits_cnt, hn.com]
      have hy := y.isLt
      show Mma.commitAt d.site.ord r (56 + 8 * y.val) = _
      have h1 : 56 + 8 * y.val ≠ 80 := by omega
      have h2 : 56 + 8 * y.val ≠ 88 := by omega
      have h3 : 56 + 8 * y.val ≠ 16 := by omega
      have h4 : 56 + 8 * y.val ≠ 24 := by omega
      have h5 : 56 + 8 * y.val ≠ 144 := by omega
      have h6 : 56 + 8 * y.val ≠ 152 := by omega
      have hr : 56 ≤ 56 + 8 * y.val ∧ 56 + 8 * y.val < 80 ∧ (56 + 8 * y.val) % 8 = 0 := by omega
      have hy' : (56 + 8 * y.val - 56) / 8 = y.val := by omega
      simp only [Mma.commitAt, h1, h2, h3, h4, h5, h6, hr, hy', ↓reduceIte, and_self]
      omega
    have e1 := TraceMma.rc_sum (Mma.ringAcq d.site.ord r)
    have e2 := TraceMma.rc_sum (Mma.ringRel d.site.ord r)
    rw [hsum, hsumR, ha 0, ha 1, ha 2, hc 0, hc 1, hc 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e1 e2 ⊢
    rw [e1, e2]
    exact ⟨ha x, hc x⟩
  rcases TraceMma.ev_mma_site hev hk with ⟨b, j, hs⟩ | ⟨b, j, hs⟩
  · obtain ⟨r, hR, -⟩ := TraceMma.qk_at hp hX htr hrecv hg hm hσ he hub hs
    exact key r hR
  · obtain ⟨r, hR, -⟩ := TraceMma.pv_at hp hX htr hrecv hg hm hσ he hub hs
    exact key r hR

end Mma

/-! ## Per-slot ordinals of a loader lane -/

section Ld
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : Frame.Tracked (ctl p L) X)
include hp hX htr

/-- **A loader lane's slot ordinals at a copy** of packet `n`: it has made `n / 3`-style
round-robin shares of arrive-ons and one more slot acquisition (`TraceLoader.cnt`). -/
theorem copy_slots {y jc pc : Nat} {sp : AsyncCopy.Spec} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (jj : Fin 3) :
    arriveOns L X y jc (.kvFull jj) = TraceLoader.cnt (kvPackets L X y jc) jj.val ∧
      polls L X y jc (.kvEmpty jj) = TraceLoader.cnt (kvPackets L X y jc + 1) jj.val := by
  obtain ⟨b, hw⟩ := TraceLoader.ld_wOf hy
  have hq := TraceLoader.in_role hp hX htr hw hc (by intros; simp)
    (TraceLoader.not_start rfl (by intros; simp) (by intros; simp) (by intros; simp) (by simp)
      (by simp))
  obtain ⟨n, i, c, -, -, hn, -, -, hpl⟩ := TraceLoader.copy_at hp hX hq hc rfl
  obtain ⟨-, d, hσ⟩ := hq
  have hg := Frame.lt_of_get hX hc
  have hub : ∀ f, (Kind.copy sp) ≠ .ub f := by intros; simp
  obtain ⟨t, ins, o, hat, hinv, hcd, hf⟩ := fires hp hX hc hub hσ
  have hEv := Loader.shape hp hinv hat hcd hf
  obtain ⟨j, A, R, t6, -, hC, -, -⟩ :=
    TraceLoader.led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨per, hv, i', c', hs⟩ := TraceLoader.copy_site hEv rfl
  rw [hs] at hC
  obtain ⟨hP, -⟩ := hC
  refine ⟨?_, by rw [hn]; exact hpl jj⟩
  rw [(hP _).2.2.2, hn]
  have h0 := (hP (.kvFull 0)).2.2.2
  have h1 := (hP (.kvFull 1)).2.2.2
  have h2 := (hP (.kvFull 2)).2.2.2
  have hk : kvPackets L X y jc = n := hn
  unfold kvPackets at hk
  rw [h0, h1, h2] at hk
  simp only [TraceLoader.FO, TraceLoader.snap, TraceLoader.cnt, Fin.val_zero, Fin.val_one,
    Fin.val_two] at hk ⊢
  omega

/-- **A loader lane's arrive-on** closes its current packet: on the packet's slot, after its 32
copies. -/
theorem arrive_slots (ht : ThreadFacts L X) {y k pc : Nat} {j : Fin 3} (hy : IsLd L y)
    (he : At X y k ⟨pc, .asyncArrive ((Mb.kvFull j).loc L (cta L y)) true⟩) :
    j.val = kvPackets L X y k % 3 ∧ copies X y k = 32 * kvPackets L X y k + 32 ∧
      arriveOns L X y k (.kvFull j) = TraceLoader.cnt (kvPackets L X y k) j.val := by
  have hg := Frame.lt_of_get hX he
  have hgate := ht.ld.kv_gate hg he rfl
  obtain ⟨b, hw⟩ := TraceLoader.ld_wOf hy
  have hub : ∀ f, (Kind.asyncArrive ((Mb.kvFull j).loc L (cta L y)) true) ≠ .ub f := by
    intros; simp
  have hq := TraceLoader.in_role hp hX htr hw he hub
    (TraceLoader.not_start rfl (by intros; simp) (by intros; simp) (by intros; simp) (by simp)
      (by simp))
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o, hat, hinv, hcd, hf⟩ := fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hcd hf
  obtain ⟨per, hv, hs⟩ := TraceLoader.aon_site hEv rfl
  obtain ⟨jj, A, R, t6, -, hC, -, -⟩ :=
    TraceLoader.led_at hp hX hg hσ (List.getElem?_eq_some_iff.mp he).1
  rw [hs] at hC
  obtain ⟨hP, hcp, -, -⟩ := hC
  have hk : kvPackets L X y k = TraceLoader.pkt per hv jj := by
    unfold kvPackets
    rw [(hP (.kvFull 0)).2.2.2, (hP (.kvFull 1)).2.2.2, (hP (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.snap, TraceLoader.kvPos, TraceLoader.cnt,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rw [(hP _).2.2.2, (hP _).1] at hgate
  simp only [TraceLoader.FO, TraceLoader.FP, TraceLoader.snap, TraceLoader.kvPos,
    TraceLoader.cnt] at hgate
  have hj := j.isLt
  refine ⟨by rw [hk]; omega, ?_, ?_⟩
  · rw [hcp, hk]
    simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.cpPos]
  · rw [(hP _).2.2.2, hk]
    simp only [TraceLoader.FO, TraceLoader.snap, TraceLoader.kvPos]

end Ld

/-! ## Ring uses of the MMAs -/

/-- MMA `(g, k)` reads the K/V ring's use `q`: QK MMA of tile `u` (`q = 2 u`) or PV MMA of tile
`u` (`q = 2 u + 1`). -/
@[expose] def MmaUse (L : Launch) (X : Execution) (g k q : Nat) : Prop :=
  ∃ st u, ∃ j : Fin 8, (Tm.Qk L X g k st u j ∧ q = 2 * u) ∨ (Tm.Pv L X g k st u j ∧ q = 2 * u + 1)

/-- The slot of ring use `q`. -/
abbrev slot (q : Nat) : Fin 3 := ⟨q % 3, Nat.mod_lt _ (by decide)⟩

theorem MmaUse.event {g k q : Nat} (h : MmaUse L X g k q) :
    ∃ pc d s acc mask, At X g k ⟨pc, .tc (.mma d s acc mask)⟩ := by
  obtain ⟨st, u, j, ⟨hq, -⟩ | ⟨hq, -⟩⟩ := h
  · obtain ⟨pc, da, db, he⟩ := hq.issue
    exact ⟨_, _, _, _, _, he⟩
  · obtain ⟨pc, db, he⟩ := hq.issue
    exact ⟨_, _, _, _, _, he⟩

theorem ringCount_mono {a b s : Nat} (h : a ≤ b) : Mma.ringCount a s ≤ Mma.ringCount b s := by
  unfold Mma.ringCount; omega

section Use
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : Frame.Tracked (ctl p L) X) (hrecv : TraceMma.MmaRecv L X)
include hp hX htr hrecv

/-- **The slot ordinals at an MMA of ring use `q`**: the lane has acquired slot `q % 3` for the
`q / 3 + 1`-th time and released it at most `q / 3` times. -/
theorem use_slot {g k q : Nat} (hg : g < L.threads) (hm : IsMma L g) (hU : MmaUse L X g k q) :
    q / 3 + 1 ≤ polls L X g k (.kvFull (slot q)) ∧ commits L X g k (.kvEmpty (slot q)) ≤ q / 3 := by
  obtain ⟨pc, d, s, acc, mask, he⟩ := hU.event
  obtain ⟨h1, h2⟩ := mma_slot hp hX htr hrecv hg hm he rfl (slot q)
  rw [h1, h2]
  obtain ⟨st, u, j, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ := hU
  · have hk := hq.kv
    have hr := ringCount_mono (s := (2 * u) % 3) hq.rel
    rw [hk]
    simp only [Mma.ringCount] at hr ⊢
    omega
  · have hk := ringCount_mono (s := (2 * u + 1) % 3) hq.kv.1
    have hr := ringCount_mono (s := (2 * u + 1) % 3) hq.rel
    simp only [Mma.ringCount] at hr hk ⊢
    omega

end Use

private theorem sb_mod (hp : Pre p L m) : L.sharedBase % 128 = 0 := by
  have := hp.shared.1; omega

/-- **The B operand of an MMA of ring use `q` is slot `q % 3` of its CTA.** -/
theorem use_b (hp : Pre p L m) {g k q d idx : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {l : Loc} (hU : MmaUse L X g k q) (hi : X.MmaIssue (g, k) d s acc mask)
    (hb : s.byteLoc .b idx = some l) :
    idx < 4096 ∧ Sh.Contains L (cta L g) (.kv (slot q)) l := by
  have hsb := sb_mod hp
  obtain ⟨st, u, j, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ := hU
  · obtain ⟨pc, da, db, he⟩ := hq.issue
    obtain ⟨-, hbb⟩ := hq.descs hi
    obtain ⟨pc', hi'⟩ := hi
    rw [he] at hi'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi'
    obtain ⟨-, -, rfl, -, -⟩ := hi'
    have hj := j.isLt
    have hidx : idx < 4096 := by
      by_contra hn
      have hv := Tm.qkDsc_valid
      unfold TcMma.OperandSpec.byteLoc at hb
      simp [Tm.qkDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv
      omega
    obtain ⟨off, ho, hl⟩ := Tm.qk_b_byteLoc (s := ⟨Tm.qkDsc, da, db, cta L g, cta L g, none, {}⟩)
      (c := cta L g) (base := L.sharedBase + 68608 + 32768 * (2 * u % 3) + 16384 * (j.val / 4))
      (j := j.val % 4) rfl rfl (by simpa [Tm.qkB] using hbb) (Nat.mod_lt _ (by decide))
      (by omega) hidx
    cases Option.some.inj (hl.symm.trans hb)
    refine ⟨hidx, rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;> simp only [Sh.base, Sh.size] <;> omega
  · obtain ⟨pc, db, he⟩ := hq.issue
    have hbb := hq.descs hi
    obtain ⟨pc', hi'⟩ := hi
    rw [he] at hi'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi'
    obtain ⟨-, -, rfl, -, -⟩ := hi'
    have hj := j.isLt
    have hidx : idx < 4096 := by
      by_contra hn
      have hv := Tm.pvDsc_valid
      unfold TcMma.OperandSpec.byteLoc at hb
      simp [Tm.pvDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv
      omega
    obtain ⟨off, ho, hl⟩ := Tm.pv_b_byteLoc
      (s := ⟨Tm.pvDsc, db, db, cta L g, cta L g, some (128 * st + 64 + 8 * j.val), {}⟩)
      (c := cta L g) (base := L.sharedBase + 68608 + 32768 * ((2 * u + 1) % 3)) (j := j.val)
      rfl rfl (by simpa [Tm.pvB] using hbb) hj (by omega) hidx
    cases Option.some.inj (hl.symm.trans hb)
    refine ⟨hidx, rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;> simp only [Sh.base, Sh.size] <;> omega

/-! ## The K/V hand-offs at a byte -/

theorem copy_covers (hX : Consistent L kernel Assumptions.all m X) {y jc pc : Nat}
    {sp : AsyncCopy.Spec} (hc : At X y jc ⟨pc, .copy sp⟩) {l : Loc} (hcov : sp.dst.Covers l) :
    AsyncCovers X (y, jc) (.write .copy) l :=
  ⟨sp.dst, true, ⟨rfl, sp, ⟨pc, hc⟩, (actualCopyShape hX ⟨pc, hc⟩).whole, rfl⟩, hcov⟩

/-- The MMA lane of a CTA is its warp-12 election winner. -/
theorem mma_lane (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    {z k pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : At X z k ⟨pc, .tc (.mma d s acc mask)⟩) : z = Protocol.elLane L X (cta L z) 12 := by
  have hz := Frame.lt_of_get hX he
  have hw : Iface.warp L z = 12 := ht.mma.mma_role hz he rfl
  obtain ⟨j, -, pce, inst, hel⟩ := ht.mma.mma_elected hz he rfl
  rw [← hw]
  exact Protocol.elLane_eq hX hz hel

section Handoff
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (htr : Frame.Tracked (ctl p L) X) (hrecv : TraceMma.MmaRecv L X) (ha : AsyncFacts L m X)
include hp hX ht htr hrecv ha

set_option maxRecDepth 4000 in
/-- **A row copy's byte is before a read of it by an MMA of the same or a later use of the
slot** (the K/V-full hand-off: the copy's packet arrive-on is observed by the MMA lane's poll). -/
theorem copy_read {y jc pc z k q idx : Nat} {sp : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l) (hcta : cta L z = cta L y)
    (hU : MmaUse L X z k q) (hs : q % 3 = kvPackets L X y jc % 3)
    (hle : kvPackets L X y jc / 3 ≤ q / 3) (hr : AsyncCovers X (z, k) (.mmaRead true idx) l) :
    AsyncBefore L X l ((y, jc), .write .copy) ((z, k), .mmaRead true idx) := by
  have hy' := Frame.lt_of_get hX hc
  obtain ⟨pcm, d, s, acc, mask, hme⟩ := hU.event
  have hz := Frame.lt_of_get hX hme
  have hm : IsMma L z := ht.mma.mma_role hz hme rfl
  set n := kvPackets L X y jc with hn
  set c := cta L y with hcd
  have hcl := Protocol.cta_lt' hy'
  have hzl := mma_lane hX ht hme
  rw [hcta] at hzl
  obtain ⟨a, hya⟩ := Protocol.kvProd_of hp hy
  have hsl : slot q = slot n := Fin.ext hs
  obtain ⟨hP, -⟩ := use_slot hp hX htr hrecv hz hm hU
  rw [hsl] at hP
  let R := Protocol.kvRing hp hX ht (Protocol.loadExtra ht) ha.spin (slot n) c
  have hpk : n / 3 + 1 ≤ okPolls ((Mb.kvFull (slot n)).loc L c) ((X.tr z).take k) := by
    have e : polls L X z k (.kvFull (slot n)) =
        okPolls ((Mb.kvFull (slot n)).loc L c) ((X.tr z).take k) := by
      show okPolls _ (pre X z k) = _
      rw [hcta]; rfl
    omega
  have hlt : n / 3 < okPolls ((Mb.kvFull (slot n)).loc L c) (X.tr z) :=
    lt_of_lt_of_le (Nat.lt_of_succ_le hpk) (Protocol.countP_take_le_all _ _ k)
  have hlt' : n / 3 < okPolls R.F (X.tr (R.cons 0)) := by
    change n / 3 < okPolls ((Mb.kvFull (slot n)).loc L c) (X.tr (Protocol.elLane L X c 12))
    rw [← hzl]; exact hlt
  obtain ⟨hS, hU'⟩ := R.full_observes hX (b := 0) hlt' a
  obtain ⟨-, ⟨pcA, hgetA⟩, hcntA, harr⟩ :=
    NoInc.S_rec (Protocol.kvFullObj hp hX ht (slot n) c) hS
  set op := NoInc.op X ((Mb.kvFull (slot n)).loc L c) (Protocol.kvProd L c) a (n / 3) with hop
  have hop1 : op.1 = y := hya.symm
  -- the copy is before its packet's arrive-on
  have hao := (copy_slots hp hX htr hy hc (slot n)).1
  have hjc : jc < op.2 := by
    by_contra hge
    have hne : op.2 ≠ jc := by
      intro h
      have h1 : X.get (y, jc) = X.get op := by rw [← hop1, ← h]
      rw [hc, hgetA] at h1
      cases h1
    have hlt2 : op.2 < jc := by omega
    have hget2 : At X y op.2 ⟨pcA, .asyncArrive ((Mb.kvFull (slot n)).loc L c) true⟩ := by
      rw [← hop1]; exact hgetA
    have := Protocol.count_lt_at (P := arriveOnTo ((Mb.kvFull (slot n)).loc L c)) hget2
      (by simp [arriveOnTo]) hlt2
    have hcnt' : ((X.tr y).take op.2).countP (arriveOnTo ((Mb.kvFull (slot n)).loc L c)) =
        n / 3 := by rw [← hop1]; exact hcntA
    rw [hcnt'] at this
    simp only [arriveOns, pre, ← hcd, TraceLoader.cnt, slot] at hao
    rw [hao] at this
    omega
  have htrack : AsyncCopy.TracksCpAsync X (y, jc) op :=
    ⟨hop1.symm, hjc, ⟨sp, ⟨pc, hc⟩, ht.ring.copy_group hy' hc rfl⟩, _, true, ⟨pcA, hgetA⟩⟩
  -- the MMA lane's poll
  obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hlt
  have hacq : acq = true := by
    have hwe' : At X z (Poll.nth X ((Mb.kvFull (slot n)).loc L c) z (n / 3))
        ⟨pcw, .wait ((Mb.kvFull (slot n)).loc L (cta L z)) par true acq sc⟩ := by
      rw [hcta]; exact hwe
    exact (ht.ring.wait hz hwe' rfl).2.1
  subst hacq
  have hjk : Poll.nth X ((Mb.kvFull (slot n)).loc L c) z (n / 3) < k := Poll.nth_lt hpk
  have hsame : SameCta L y z := ⟨hy', hz, hcta.symm⟩
  change MBarrier.UpdateBeforeWait (X.objects ((Mb.kvFull (slot n)).loc L c))
    (.async op .arriveOn) (.thread (Protocol.elLane L X c 12,
      Poll.nth X ((Mb.kvFull (slot n)).loc L c) (Protocol.elLane L X c 12) (n / 3))) at hU'
  rw [← hzl] at hU'
  refine ⟨copy_covers hX hc hcov, hr, .inl ⟨(z, Poll.nth X ((Mb.kvFull (slot n)).loc L c) z
    (n / 3)), .inr ⟨sc, ⟨_, _, .inr ⟨op, true, rfl, htrack, ⟨pcA, hgetA⟩, harr⟩,
      ⟨⟨pcw, par, hwe⟩, hU'⟩⟩, ScopesMeet.of_sameCta hsame⟩, ?_⟩⟩
  exact .single (.inl (po_of_source_not_access rfl hjk (Protocol.lt_len_of_at hme)
    (by simp [hwe, Event.acc])))

set_option maxRecDepth 4000 in
/-- **A copy of a later use of a slot follows an observation of an MMA of an earlier use** (the
K/V-empty hand-off: the copy's lane polled the release that tracks the MMA). -/
theorem release_obs {y jc pc z k q : Nat} {sp : AsyncCopy.Spec} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcta : cta L z = cta L y)
    (hU : MmaUse L X z k q) (hs : q % 3 = kvPackets L X y jc % 3)
    (hlt : q / 3 < kvPackets L X y jc / 3) :
    ∃ w sc, (∀ p : Part, (p = .mmaDone ∨ ∃ isB idx, p = .mmaRead isB idx) →
      AsyncObserved X (z, k) p w true sc) ∧ ScopesMeet L .cluster z sc w.1 ∧
      baseCausality L X w (y, jc) := by
  have hy' := Frame.lt_of_get hX hc
  obtain ⟨pcm, d, s, acc, mask, hme⟩ := hU.event
  have hz := Frame.lt_of_get hX hme
  have hm : IsMma L z := ht.mma.mma_role hz hme rfl
  set n := kvPackets L X y jc with hn
  set c := cta L y with hcd
  have hzl := mma_lane hX ht hme
  rw [hcta] at hzl
  obtain ⟨a, hya⟩ := Protocol.kvProd_of hp hy
  have hsl : slot q = slot n := Fin.ext hs
  obtain ⟨-, hrel⟩ := use_slot hp hX htr hrecv hz hm hU
  rw [hsl] at hrel
  let R := Protocol.kvRing hp hX ht (Protocol.loadExtra ht) ha.spin (slot n) c
  -- the copy's lane acquired the slot for packet `n`
  have hpl := (copy_slots hp hX htr hy hc (slot n)).2
  have hpk : q / 3 + 1 + 1 ≤ okPolls ((Mb.kvEmpty (slot n)).loc L c) ((X.tr y).take jc) := by
    have e : polls L X y jc (.kvEmpty (slot n)) =
        okPolls ((Mb.kvEmpty (slot n)).loc L c) ((X.tr y).take jc) := rfl
    rw [← e, hpl]
    simp only [TraceLoader.cnt]
    omega
  have hlt2 : q / 3 + 1 < okPolls ((Mb.kvEmpty (slot n)).loc L c) (X.tr y) :=
    lt_of_lt_of_le (Nat.lt_of_succ_le hpk) (Protocol.countP_take_le_all _ _ jc)
  have hlt2' : q / 3 + 1 < okPolls R.E (X.tr (R.prod a)) := by
    change q / 3 + 1 < okPolls ((Mb.kvEmpty (slot n)).loc L c) (X.tr (Protocol.kvProd L c a))
    rw [← hya]; exact hlt2
  obtain ⟨hSE, hUE⟩ := R.empty_observes hX (a := a) hlt2' 0
  have N := Protocol.notifyObj hp hX ht (Protocol.commitFam_kv (slot n)) c
  obtain ⟨-, pcc, spc, hgetc, hmb, htg, hcntc⟩ := N.S_rec hSE
  set E := (Mb.kvEmpty (slot n)).loc L c with hE
  set cmk := Notify.cm X (Protocol.elLane L X c 12) E (q / 3) with hcmk
  set rk := Notify.rank X E (Protocol.elLane L X c 12) E (q / 3) with hrk
  rw [← hzl] at hgetc hcntc
  -- the release follows the MMA
  have hkc : k < cmk := by
    by_contra hge
    have hne : cmk ≠ k := by
      intro h
      rw [h, hme] at hgetc
      cases hgetc
    have hlt3 : cmk < k := by omega
    have := Protocol.count_lt_at (P := commitsTo E) hgetc (by simp [commitsTo, hmb]) hlt3
    rw [hcntc] at this
    have e : commits L X z k (.kvEmpty (slot n)) = ((X.tr z).take k).countP (commitsTo E) := by
      show (pre X z k).countP _ = _
      rw [hcta]; rfl
    omega
  have htrack : TracksMma X (z, k) (z, cmk) :=
    ⟨rfl, hkc, .inl ⟨_, _, _, _, ⟨pcm, hme⟩⟩, spc, ⟨pcc, hgetc⟩⟩
  -- the lane's poll
  obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hlt2
  have hacq : acq = true := by
    have hwe' : At X y (Poll.nth X E y (q / 3 + 1))
        ⟨pcw, .wait ((Mb.kvEmpty (slot n)).loc L (cta L y)) par true acq sc⟩ := hwe
    exact (ht.ring.wait hy' hwe' rfl).2.1
  subst hacq
  have hjk : Poll.nth X E y (q / 3 + 1) < jc := Poll.nth_lt hpk
  change MBarrier.UpdateBeforeWait (X.objects E) (.async (Protocol.elLane L X c 12, cmk)
      (.tcNotify rk)) (.thread (Protocol.kvProd L c a,
        Poll.nth X E (Protocol.kvProd L c a) (q / 3 + 1))) at hUE
  rw [← hzl, ← hya] at hUE
  have hwo : WaitObserves X (.async (z, cmk) (.tcNotify rk)) (y, Poll.nth X E y (q / 3 + 1)) E
      true sc := ⟨⟨pcw, par, hwe⟩, hUE⟩
  have hpres : rk ∈ X.tcNotified (z, cmk) :=
    Protocol.commit_seen_present hX (c := y / L.block) ⟨_, E, true, sc, hy', rfl, hwo⟩
  have hsame : SameCta L z y := ⟨hz, hy', hcta⟩
  refine ⟨(y, Poll.nth X E y (q / 3 + 1)), sc, ?_, ScopesMeet.of_sameCta hsame, ?_⟩
  · rintro p (rfl | ⟨isB, idx, rfl⟩) <;>
      exact ⟨_, E, ⟨(z, cmk), spc, rk, rfl, htrack, ⟨pcc, hgetc⟩, htg, hpres⟩, hwo⟩
  exact .single (.inl (po_of_source_not_access rfl hjk (Protocol.lt_len_of_at hc)
    (by simp [hwe, Event.acc])))

/-- **An MMA's read of a slot byte is before a copy of a later use of the slot.** -/
theorem read_copy {y jc pc z k q idx : Nat} {sp : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l) (hcta : cta L z = cta L y)
    (hU : MmaUse L X z k q) (hs : q % 3 = kvPackets L X y jc % 3)
    (hlt : q / 3 < kvPackets L X y jc / 3) (hr : AsyncCovers X (z, k) (.mmaRead true idx) l) :
    AsyncBefore L X l ((z, k), .mmaRead true idx) ((y, jc), .write .copy) := by
  obtain ⟨w, sc, hob, hsc, hb⟩ := release_obs hp hX ht htr hrecv ha hy hc hcta hU hs hlt
  exact ⟨hr, copy_covers hX hc hcov, .inl ⟨w, .inr ⟨sc, hob _ (.inr ⟨_, _, rfl⟩), hsc⟩, hb⟩⟩

end Handoff

/-- **The MMAs of a released use read its slot** (trace fact of the MMA lane, old
`Mma.kv_block` / `kv_release_read`): before the MMA lane's commit to a K/V-empty object with `c`
earlier ones, an MMA of ring use `3 c + t` reads every byte of slot `t`. -/
@[expose] def KvReleaseReads (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc l} {sp : TcCommit.Spec} {t : Fin 3}, g < L.threads →
    At X g k ⟨pc, .tc (.commit sp)⟩ → sp.mbar = (Mb.kvEmpty t).loc L (cta L g) →
    Sh.Contains L (cta L g) (.kv t) l →
    ∃ k' < k, ∃ q idx, MmaUse L X g k' q ∧ q % 3 = t.val ∧ q / 3 = commits L X g k (.kvEmpty t) ∧
      AsyncCovers X (g, k') (.mmaRead true idx) l

/-- **Every packet is used by the time of an O-full poll** (trace fact of the tile schedule,
old `packetsUsed` / `kv_read_before`): once a correction lane of the CTA has passed an O-full
poll, each byte a row copy of packet `n` wrote is read by an MMA of ring use `n` of the CTA. -/
@[expose] def KvUsed (L : Launch) (X : Execution) : Prop :=
  ∀ {y jc pc l h j pcw par acq sc} {sp : AsyncCopy.Spec} {sto : Fin 2}, IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l → h < L.threads → IsCorr L h →
    cta L h = cta L y →
    At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩ →
    ∃ z k idx, cta L z = cta L y ∧ MmaUse L X z k (kvPackets L X y jc) ∧
      AsyncCovers X (z, k) (.mmaRead true idx) l

/-- **The Q operand bytes are written** (dataflow of the Q tensor loads, from `LdValues.q_box` and
the box geometry): each byte a QK MMA of stage `st` reads from its Q stage is written by a byte
of a Q tensor copy of the stage. -/
@[expose] def QWrites (L : Launch) (X : Execution) : Prop :=
  ∀ {z k st u d idx : Nat} {j : Fin 8} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc}, st < 2 → Tm.Qk L X z k st u j → X.MmaIssue (z, k) d s acc mask →
    s.byteLoc .a idx = some l →
    ∃ (g' k' pc al x y w : Nat) (sp : TensorCopy.Spec) (stq : Fin 2) (a : Acc) (bs : List Byte),
      stq.val = st ∧ At X g' k' ⟨pc, .tensorIssue al sp⟩ ∧
      sp.mbar = (Mb.qFull stq).loc L (cta L g') ∧ TensorCopy.writeLoc sp x y w = some l ∧
      X.MemWrites (.async (g', k') (.write (.load x y w))) a bs ∧ a.Covers l

/-- **The MMAs before a K/V release** (trace fact of the MMA lane, old `Mma.kv_block`): before the
lane's commit to a K/V-empty object of slot `t` with `c` earlier ones, it issued each of the eight
steps of an MMA block of ring use `3 c + t` (QK for even uses, PV for odd ones). -/
@[expose] def KvReleaseSteps (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc} {sp : TcCommit.Spec} {t : Fin 3}, g < L.threads →
    At X g k ⟨pc, .tc (.commit sp)⟩ → sp.mbar = (Mb.kvEmpty t).loc L (cta L g) →
    ∀ j : Fin 8, ∃ k' < k, ∃ st u,
      (Tm.Qk L X g k' st u j ∧ 3 * commits L X g k (.kvEmpty t) + t.val = 2 * u) ∨
      (Tm.Pv L X g k' st u j ∧ 3 * commits L X g k (.kvEmpty t) + t.val = 2 * u + 1)

/-! ## The K/V orders (`LoadOrdersRest.row_mma`, `row_row`) -/

/-- **An MMA's B-operand read of a byte**: an MMA of a ring use `q` reading the byte in slot
`q % 3` of its CTA. -/
theorem mma_read (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) {g k idx : Nat} {l : Loc}
    (hr : AsyncCovers X (g, k) (.mmaRead true idx) l) :
    g < L.threads ∧ IsMma L g ∧ ∃ q d s acc mask, MmaUse L X g k q ∧
      X.MmaIssue (g, k) d s acc mask ∧ s.byteLoc .b idx = some l ∧ idx < 4096 ∧
      Sh.Contains L (cta L g) (.kv (slot q)) l := by
  obtain ⟨a, w, ⟨-, hz, hfp⟩, hcov⟩ := hr
  have hl := Protocol.loc_of_one hz hcov
  subst hl
  rcases hfp with ⟨d, s, acc, mask, hi, hb⟩ | ⟨c, -, -, ⟨pc, he⟩, -⟩
  swap
  · exact (ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl).elim
  obtain ⟨pc, he⟩ := id hi
  have hg := Frame.lt_of_get hX he
  have hm : IsMma L g := ht.mma.mma_role hg he rfl
  obtain ⟨st, -, u, j, h | h⟩ := ht.mma.mma hg hm he rfl
  · have hU : MmaUse L X g k (2 * u) := ⟨st, u, j, .inl ⟨h, rfl⟩⟩
    obtain ⟨hidx, hc⟩ := use_b hp hU hi hb
    exact ⟨hg, hm, _, _, _, _, _, hU, hi, hb, hidx, hc⟩
  · have hU : MmaUse L X g k (2 * u + 1) := ⟨st, u, j, .inr ⟨h, rfl⟩⟩
    obtain ⟨hidx, hc⟩ := use_b hp hU hi hb
    exact ⟨hg, hm, _, _, _, _, _, hU, hi, hb, hidx, hc⟩

/-- Two slots of the K/V ring sharing a byte are one slot of one CTA. -/
theorem slot_eq {c c' : Nat} {t t' : Fin 3} {l : Loc} (h : Sh.Contains L c (.kv t) l)
    (h' : Sh.Contains L c' (.kv t') l) : c = c' ∧ t = t' := by
  obtain ⟨-, h1, h2 | ⟨h2, -⟩⟩ := h
  swap
  · cases h2
  obtain ⟨-, h1', h2' | ⟨h2', -⟩⟩ := h'
  swap
  · cases h2'
  simp only [Sh.base, Sh.size] at h2 h2'
  have := t.isLt
  have := t'.isLt
  exact ⟨h1.symm.trans h1', Fin.ext (by omega)⟩

theorem swOff_cover : ∀ r < 8, ∀ ch < 8,
    TraceLoader.swOff (8 * r + (ch ^^^ r)) = 128 * r + 16 * ch ∧ 8 * r + (ch ^^^ r) < 64 := by
  decide

theorem swOff_448 (t : Nat) : TraceLoader.swOff (448 + t) = TraceLoader.swOff t := by
  have h1 : (448 + t) % 64 = t % 64 := by omega
  have h2 : (448 + t) % 8 = t % 8 := by omega
  simp only [TraceLoader.swOff, h1, h2]

/-- **`KvReleaseReads` from the MMA blocks before a release**: the eight steps of a block read
every byte of their slot (`Tm.qk_cover`, `Tm.pv_cover`). -/
theorem kvReleaseReads (hp : Pre p L m) (hK : KvReleaseSteps L X) : KvReleaseReads L X := by
  intro g k pc l sp t hg he hm hl
  obtain ⟨hsp, hlc, hin | ⟨hin, -⟩⟩ := hl
  swap
  · cases hin
  simp only [Sh.base, Sh.size] at hin
  obtain ⟨ls, lc, la⟩ := l
  simp only at hsp hlc hin
  subst hsp hlc
  set c := commits L X g k (.kvEmpty t) with hcd
  set off := la - (L.sharedBase + 68608 + 32768 * t.val) with hoff
  have hla : la = L.sharedBase + 68608 + 32768 * t.val + off := by omega
  have hsb := sb_mod hp
  have ht3 := t.isLt
  rcases Nat.even_or_odd' (3 * c + t.val) with ⟨u0, hev | hod⟩
  · -- a K use
    have hbase : (L.sharedBase + 68608 + 32768 * t.val + 16384 * (off / 16384)) % 128 = 0 := by
      omega
    obtain ⟨j4, hj4, idx, hidx, hcov⟩ := Tm.qk_cover (off := off % 16384) hbase
      (Nat.mod_lt _ (by decide))
    obtain ⟨k', hk', st, u, ⟨hq, hu⟩ | ⟨-, hu⟩⟩ := hK hg he hm ⟨4 * (off / 16384) + j4, by omega⟩
    swap
    · omega
    obtain ⟨pcq, da, db, hi⟩ := hq.issue
    have hmma : X.MmaIssue (g, k') _ _ _ _ := ⟨pcq, hi⟩
    have hbb := (hq.descs hmma).2
    have hb := (hcov _ (g / L.block) rfl rfl rfl).2 (by
      rw [hbb]
      simp only [Tm.qkB]
      have e1 : (4 * (off / 16384) + j4) / 4 = off / 16384 := by omega
      have e2 : (4 * (off / 16384) + j4) % 4 = j4 := by omega
      have e3 : 2 * u % 3 = t.val := by omega
      rw [e1, e2, e3])
    refine ⟨k', hk', 2 * u, idx, ⟨st, u, _, .inl ⟨hq, rfl⟩⟩, by omega, by omega,
      Protocol.mma_covers hmma (isB := true) ?_⟩
    simp only [↓reduceIte]
    rw [hb, hla]
    congr 2
    omega
  · -- a V use
    have hbase : (L.sharedBase + 68608 + 32768 * t.val) % 128 = 0 := by omega
    obtain ⟨j8, hj8, idx, hidx, hcov⟩ := Tm.pv_cover hbase (show off < 32768 by omega)
    obtain ⟨k', hk', st, u, ⟨-, hu⟩ | ⟨hq, hu⟩⟩ := hK hg he hm ⟨j8, hj8⟩
    · omega
    obtain ⟨pcq, db, hi⟩ := hq.issue
    have hmma : X.MmaIssue (g, k') _ _ _ _ := ⟨pcq, hi⟩
    have hbb := hq.descs hmma
    have hb := hcov _ (g / L.block) rfl rfl (by
      rw [hbb]
      simp only [Tm.pvB]
      have e3 : (2 * u + 1) % 3 = t.val := by omega
      rw [e3])
    refine ⟨k', hk', 2 * u + 1, idx, ⟨st, u, _, .inr ⟨hq, rfl⟩⟩, by omega, by omega,
      Protocol.mma_covers hmma (isB := true) ?_⟩
    simp only [↓reduceIte]
    rw [hb, hla]
    rfl
/-- The closed-form counts at a K/V release: the release is ring use `q`, of slot `q % 3` with
`q / 3` earlier releases of the slot; a K use follows the S-full commit of its tile (stage 0) and a
V use the P-full poll of its tile (stage 0). -/
theorem rel_counts (c : Fin 12) (r t : Nat) (ht : t < 3)
    (ho : Mma.cmO r c = 56 + 8 * t)
    (hpre : (Mma.Site.cm c).ord < 20 → r = 0) :
    Mma.ringCount (Mma.ringRel (Mma.Site.cm c).ord r) t * 3 + t =
        Mma.ringRel (Mma.Site.cm c).ord r ∧
      ((Mma.ringRel (Mma.Site.cm c).ord r % 2 = 0 ∧
          Mma.ringRel (Mma.Site.cm c).ord r / 2 + 1 ≤ Mma.commitAt (Mma.Site.cm c).ord r 80) ∨
        (Mma.ringRel (Mma.Site.cm c).ord r % 2 = 1 ∧
          Mma.ringRel (Mma.Site.cm c).ord r / 2 + 1 ≤ Mma.acqAt (Mma.Site.cm c).ord r 96)) := by
  fin_cases c <;>
    simp [Mma.cmO, Mma.Site.ord, Mma.ringRel, Mma.ringCount, Mma.pq, Mma.commitAt, Mma.acqAt]
      at ho hpre ⊢
  all_goals omega

section Steps
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (htr : Frame.Tracked (ctl p L) X)
include hp hX ht htr

omit hp hX htr in
/-- The PV steps of a tile before a commit follow its step 0. -/
private theorem pv_steps {g k pc st u i0 : Nat} {sp : TcCommit.Spec}
    (he : At X g k ⟨pc, .tc (.commit sp)⟩) (h0 : Tm.Pv L X g i0 st u 0) (hi0 : i0 < k) :
    ∀ n (hn : n < 8), ∃ i < k, Tm.Pv L X g i st u ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨i0, hi0, h0⟩
  | succ n ih =>
    intro hn
    obtain ⟨i, hi, hP⟩ := ih (by omega)
    obtain ⟨i', -, hi', hP'⟩ := ht.mma.pv_next hP (j' := ⟨n + 1, hn⟩) rfl hi he (.inr ⟨sp, rfl⟩)
    refine ⟨i', lt_of_le_of_ne hi' fun h => ?_, hP'⟩
    obtain ⟨pc', db, he'⟩ := hP'.issue
    rw [h, he] at he'
    cases he'

/-- **`KvReleaseSteps`** from the MMA lane's ledger at its K/V release (`rel_counts`): a K release
follows the S-full commit of its tile (`MmaFacts.s_commit`), a V release the P-full poll of its
tile and hence its PV block (`pv_before`, `pv_next`). -/
theorem kvReleaseSteps : KvReleaseSteps L X := by
  intro g k pc sp t hg he hm j
  obtain ⟨hmm, d, c, r, hσ, hs, hQ, hloc⟩ := TraceMma.commit_full hp hX htr ht.ring hg he rfl
  have ho : Mma.cmO r c = 56 + 8 * t.val := by
    rw [hloc, TraceMma.loc_bl] at hm
    exact TraceMma.bl_inj.mp hm
  have hpre : (Mma.Site.cm c).ord < 20 → r = 0 := by rw [← hs]; exact hQ.1.pre
  obtain ⟨hq3, hcase⟩ := rel_counts c r t.val t.isLt ho hpre
  have hn := hQ.1
  rw [hs] at hn
  have hcom : commits L X g k (.kvEmpty t) =
      Mma.ringCount (Mma.ringRel (Mma.Site.cm c).ord r) t.val := by
    rw [TraceMma.commits_cnt, hn.com]
    have hy := t.isLt
    show Mma.commitAt (Mma.Site.cm c).ord r (56 + 8 * t.val) = _
    have h1 : 56 + 8 * t.val ≠ 80 := by omega
    have h2 : 56 + 8 * t.val ≠ 88 := by omega
    have h3 : 56 + 8 * t.val ≠ 16 := by omega
    have h4 : 56 + 8 * t.val ≠ 24 := by omega
    have h5 : 56 + 8 * t.val ≠ 144 := by omega
    have h6 : 56 + 8 * t.val ≠ 152 := by omega
    have hr : 56 ≤ 56 + 8 * t.val ∧ 56 + 8 * t.val < 80 ∧ (56 + 8 * t.val) % 8 = 0 := by omega
    have hy' : (56 + 8 * t.val - 56) / 8 = t.val := by omega
    simp only [Mma.commitAt, h1, h2, h3, h4, h5, h6, hr, hy', ↓reduceIte, and_self]
    omega
  rw [hcom]
  set q := Mma.ringRel (Mma.Site.cm c).ord r with hqd
  have hst : 0 < 2 := by decide
  rcases hcase with ⟨hev, hsc⟩ | ⟨hod, hpp⟩
  · -- a K release: the S-full commit of tile `q / 2`
    have hsc' : q / 2 + 1 ≤ ((X.tr g).take k).countP
        (commitsTo ((Mb.sFull ⟨0, hst⟩).loc L (cta L g))) := by
      have e := TraceMma.commits_cnt (L := L) (X := X) (g := g) (k := k) (.sFull ⟨0, hst⟩)
      rw [hn.com] at e
      simp only [↓reduceIte, Mb.off] at e
      exact hsc.trans (e.symm.le.trans (le_of_eq rfl))
    obtain ⟨i, e, hik, hei, hpe, hcnt⟩ := V5.Core.exists_nthEv hsc'
    obtain ⟨sp', hk', hmb'⟩ := Protocol.commitsTo_kind hpe
    obtain ⟨i', hi', hQk⟩ := ht.mma.s_commit hg hei hk' hmb' j
    have hc' : commits L X g i (.sFull ⟨0, hst⟩) = q / 2 := hcnt
    rw [hc'] at hQk
    exact ⟨i', hi'.trans hik, 0, q / 2, .inl ⟨hQk, by omega⟩⟩
  · -- a V release: the PV block of tile `q / 2`
    have hpp' : q / 2 + 1 ≤ Tm.pPolls L X g 0 k := by
      have e := TraceMma.polls_cnt (L := L) (X := X) (g := g) (k := k) (.pFull ⟨0, hst⟩)
      rw [hn.acq] at e
      exact hpp.trans (e.symm.le.trans (le_of_eq rfl))
    obtain ⟨i0, hi0, h0⟩ := ht.mma.pv_before hst hmm he (.inr ⟨sp, rfl⟩) hpp'
    have hi0' : i0 < k := lt_of_le_of_ne hi0 fun h => by
      obtain ⟨pc', db, he'⟩ := h0.issue
      rw [h, he] at he'
      cases he'
    obtain ⟨i, hi, hP⟩ := pv_steps ht he h0 hi0' j.val j.isLt
    exact ⟨i, hi, 0, q / 2, .inr ⟨hP, by omega⟩⟩

end Steps

/-- **`QWrites` from the loader values**: the Q byte a QK MMA reads is element
`(row, 16 j + k)` of its Q stage (`Values.qk_a_loc`), written by the stage's notified box
`(16 j + k) / 64` (`Values.q_copy_exists`, `LdValues.q_box`, `Values.qbox_written`). -/
theorem qWrites (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) {T : TileMap} (hT : TileCover p L T)
    (hld : LdValues p L X T) (htf : TileFacts L X T) : QWrites L X := by
  intro z k st u d idx j s acc mask l hst hR hi hb
  obtain ⟨t, hTc⟩ := htf.mma_tile hi
  obtain ⟨pcq, da, db, heq⟩ := hR.issue
  obtain ⟨hA, hB⟩ := hR.descs hi
  obtain ⟨pc0, he0⟩ := hi
  rw [heq] at he0
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
  obtain ⟨-, -, rfl, -, -⟩ := he0
  simp only at hA hB
  subst hA hB
  have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
  have hidx : idx < 4096 := by
    by_contra hn
    have hv := Tm.qkDsc_valid
    unfold TcMma.OperandSpec.byteLoc at hb
    simp [Tm.qkDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv
    omega
  have hj := j.isLt
  set row := idx / 32
  set kk := idx / 2 % 16
  set zz := idx % 2
  have hid : idx = 2 * (row * 16 + kk) + zz := by omega
  have hloc := Values.qk_a_loc (L := L) (st := st) (n := 2 * u % 3) (c := z / L.block) (j := j)
    hsb (row := row) (k := kk) (z := zz) (by omega) (by omega) (by omega)
  rw [← hid, hb] at hloc
  cases Option.some.inj hloc
  set dd := 16 * j.val + kk with hdd
  obtain ⟨y, i, pc, al, sp, o, hget, hy, hyc, hmb, hcnt, ho, hn⟩ :=
    Values.q_copy_exists hp hX ht ha.spin hst hR ⟨dd / 64, by omega⟩
  obtain ⟨⟨addr, pci, hIssue⟩, -, -⟩ := hX.tensor (y, i) o ho
  have hos : o.spec = sp := by
    rw [hget] at hIssue
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hIssue
    exact hIssue.2.2.symm
  have hmb' : sp.mbar = (Mb.qFull ⟨st, hst⟩).loc L (cta L y) := by rw [hyc]; exact hmb
  have hTy : T (cta L y) = some t := by rw [hyc]; exact hTc
  obtain ⟨q', hq', -, hbox⟩ := hld.q_box hy hget rfl hmb' t hTy
  rw [← hos] at hbox
  have hqb : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val q').addr = L.sharedBase + 3072 +
      32768 * st + 16384 * q' := by
    simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hst]
    omega
  have hbase : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val q').addr % 1024 = 0 := by
    rw [hqb]; omega
  have hw0 := Values.qbox_writeLoc hbox hbase (x := 0) (y := 0) (z := 0) (by decide) (by decide)
    (by decide)
  rw [hos] at hw0
  have hq0 := ht.ld.q_box hy hget hmb' hw0
  have hqq : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val
      (issues L X y i (.qFull ⟨st, hst⟩))).addr = L.sharedBase + 3072 + 32768 * st +
      16384 * (dd / 64) := by
    simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hst, hcnt]
    omega
  rw [hqq] at hq0
  simp only [hqb] at hq0
  have hqe : q' = dd / 64 := by
    simp only [show (0 / 8 ^^^ 0 % 8 : Nat) = 0 from rfl] at hq0
    omega
  subst hqe
  have hwl := Values.qbox_writeLoc hbox hbase (x := dd % 64) (y := row) (z := zz) (by omega)
    (by omega) (by omega)
  have hloc2 : (⟨(qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).space,
      (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).cta,
      (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).addr + (128 * row +
        16 * (dd % 64 / 8 ^^^ row % 8) + 2 * (dd % 64 % 8) + zz)⟩ : Loc) =
      Values.qElemLoc L (z / L.block) st row dd zz := by
    rw [hqb]
    simp only [qBoxLoc, Values.qElemLoc, hyc, Loc.mk.injEq, true_and]
    refine ⟨rfl, ?_⟩
    omega
  rw [hloc2] at hwl
  have hhd : t.head < p.heads := (hT.ok _ _ hTy).2.head
  have hwr := Values.qbox_written hp hX ha.tensor ho hn (by omega) hhd hbox hwl
  rw [hos] at hwl
  exact ⟨y, i, pc, al, dd % 64, row, zz, sp, ⟨st, hst⟩, _, _, rfl, hget, hmb', hwl, hwr,
    ⟨rfl, rfl, le_rfl, by simp⟩⟩

section Blocks
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan

theorem mma_ceil (x : BitVec 64) : Mma.ceil128 x = Correction.ceil128 x := rfl

theorem mma_row (g : Nat) :
    (Mma.coords p L g (TraceScanMma.vAt p (g / L.block)).sc).row =
      addi (shl (add32 (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false))).nt
        (not32 (fdiv (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false)))).n2
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false)))).d2))) 8) 256 := by
  simp only [Mma.coords, Epilogue.coords, TraceSoft.rowOff_fdiv, TraceScanMma.vAt,
    TraceScanMma.schedAt, chosenD, TraceScanMma.ctaW_eq]


/-- **The MMA warp's K/V blocks are the tile's** (the MMA analogue of `Corr.corr_blocks`). -/
theorem mma_blocks (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    Mma.blocks p L g (TraceScanMma.vAt p (g / L.block)) = W t.n := by
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨hPk, hch, hW, ht', -, -, hco⟩ := (scan_tile hp hc).1 t ht
  obtain ⟨hrow, -, -, -⟩ := hco g rfl
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, -⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  obtain ⟨hq01, hqk, hk31⟩ := hp.lengths t.batch hb
  have hbb := batch_lt hp
  have hq1 := qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hrowt : t.row = 256 * (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by
    rw [ht']; rfl
  have hn : t.n = Thread.tileBlocks p t.batch
      (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by rw [ht']; rfl
  have hX : shl (add32 (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false))).nt
        (not32 (fdiv (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false)))).n2
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false)))).d2))) 8 = W t.row := by
    apply Corr.addi30_inv (Corr.shl_lt _ _) (by unfold Params.qLength at hv1; omega)
    rw [← hrow]
    rfl
  have hc1 : TraceScanMma.chosen1 p (g / L.block) = W t.batch := hch
  have hukw : (TraceScanMma.vAt p (g / L.block)).ukw = W (p.kLength t.batch) := by
    simp only [TraceScanMma.vAt, Mma.ukv, hc1, r32_W (show t.batch < 2 ^ 32 by omega),
      toNat_W (show t.batch < 2 ^ 64 by omega)]
  have hc0 : (TraceScanMma.vAt p (g / L.block)).sc.c0 = W (p.qOffset t.batch) := by
    simp only [TraceScanMma.vAt, TraceScanMma.schedAt]; rw [hc1, qv_W hp (by omega)]
  have hc1' : (TraceScanMma.vAt p (g / L.block)).sc.c1 = W (p.qOffset (t.batch + 1)) := by
    simp only [TraceScanMma.vAt, TraceScanMma.schedAt]
    rw [hc1, addi1_W (by omega), qv_W hp (by omega)]
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  have hr : (Mma.coords p L g (TraceScanMma.vAt p (g / L.block)).sc).row = W (t.row + 256) := by
    rw [mma_row, hX]
    apply BitVec.eq_of_toNat_eq
    rw [TraceSoft.t_addi, toNat_W (by omega), toNat_W (by omega)]
    have h256 : (i32 256).toNat = 256 := by decide
    rw [h256]
    unfold Params.qLength at hv1
    omega
  have hin : add32 (add32 (TraceScanMma.vAt p (g / L.block)).ukw
      (Mma.coords p L g (TraceScanMma.vAt p (g / L.block)).sc).row)
      (sub32 (TraceScanMma.vAt p (g / L.block)).sc.c0 (TraceScanMma.vAt p (g / L.block)).sc.c1) =
      W (p.kLength t.batch + t.row + 256 - p.qLength t.batch) := by
    rw [hr, hukw, hc0, hc1']
    apply BitVec.eq_of_toNat_eq
    rw [TraceSoft.t_add32, TraceSoft.t_add32, TraceSoft.t_sub32, toNat_W (by omega),
      toNat_W (by omega), toNat_W (by omega), toNat_W (by omega), toNat_W (by omega)]
    unfold Params.qLength at hv1 hql hqk ⊢
    omega
  unfold Mma.blocks
  rw [hin, hukw, mma_ceil, mma_ceil, Corr.ceil128_W (by omega), Corr.ceil128_W (by omega),
    min32_W (by omega) (by omega), hn]
  congr 1
  simp only [Thread.tileBlocks]
  rw [hrowt]
  unfold Params.qLength at hv1 hqk ⊢
  omega


theorem mmaBlocks_tile (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    TraceScanMma.mmaBlocks p L g = (t.n : Int) := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some ht
  have hkl := (hp.lengths b hW.1).2.2
  have hn : (Thread.workTile p (g / L.block) b).n < 2 ^ 31 := by
    simp only [Thread.workTile, Thread.tileBlocks]; omega
  unfold TraceScanMma.mmaBlocks Mma.Bs
  rw [mma_blocks hp hg ht, r32_W (by omega)]
  exact toSigned_W hn

end Blocks

/-- **The MMA warp's K/V block count is its tile's** (scheduler arithmetic, no execution: the MMA
warp's `Mma.blocks` of the reference words `TraceScanMma.vAt` of a CTA with tile `t` is `t.n`;
the MMA analogue of `TraceScan.Corr.corr_blocks`). -/
@[expose] def MmaBlocksTile (p : Params) (L : Launch) : Prop :=
  ∀ g (t : Tile), g < L.threads → Thread.tileMap p L (g / L.block) = some t →
    TraceScanMma.mmaBlocks p L g = (t.n : Int)

theorem mmaBlocksTile (hp : Pre p L m) : MmaBlocksTile p L :=
  fun _ _ hg ht => mmaBlocks_tile hp hg ht

set_option maxRecDepth 4000 in
/-- **`KvUsed`**: a correction lane's O-full poll observes an O-full commit of the MMA lane, which
is at the end of its pipeline (`2 · blocks` K/V releases before it, `blocks = t.n`); the packet of
a row copy is one of the tile's `2 t.n` uses (`LdValues.kv_src`), so its release precedes the
commit and the MMAs before that release read the byte (`kvReleaseReads`). -/
theorem kvUsed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (ctl p L) X) (hll : Facts.LdLedgers p L X)
    (hVl : LdValues p L X (Thread.tileMap p L)) (hVt : TileFacts L X (Thread.tileMap p L)) :
    KvUsed L X := by
  have hMB := mmaBlocksTile hp
  intro y jc pc l h j pcw par acq sc sp sto hy hc hcov hh hcr hhc hw
  have hyl := Frame.lt_of_get hX hc
  have hK : KvReleaseReads L X := kvReleaseReads hp (kvReleaseSteps hp hX ht htr)
  have hKS : KvReleaseSteps L X := kvReleaseSteps hp hX ht htr
  -- the observed O-full commit
  obtain ⟨k1, pc1, sp1, -, he1, hm1, -⟩ := Protocol.o_observes hp hX ht sto hw
  set z := Protocol.RingsTmem.commitLane L X (cta L h) with hzd
  have hz := Frame.lt_of_get hX he1
  obtain ⟨hmz, d, c, r, hσ, hs, hQ, hloc⟩ := TraceMma.commit_full hp hX htr ht.ring hz he1 rfl
  have hzc : cta L z = cta L h := by
    obtain ⟨b, hb, -, -⟩ := ht.ring.commit hz he1 rfl
    rw [hm1] at hb
    exact (Protocol.Mb.loc_inj hb).2.symm
  have ho : Mma.cmO r c = 144 + 8 * sto.val := by
    rw [hloc, ← hzc, TraceMma.loc_bl] at hm1
    exact TraceMma.bl_inj.mp hm1
  have hc10 : c = 10 ∨ c = 11 := by
    have := sto.isLt
    fin_cases c <;> simp [Mma.cmO] at ho ⊢ <;> omega
  -- the blocks at the commit
  have hrz : Role.ofWarp (Thread.warp L z) = .mma := by
    have : Thread.warp L z = 12 := hmz
    rw [this]; decide
  obtain ⟨-, hrb⟩ := Facts.sched_core hp hX hll
  have hk1 := (List.getElem?_eq_some_iff.mp he1).1
  obtain ⟨k0, -, hstep⟩ := TraceScanMma.inv hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) Facts.follows_mma hz hrz
    k1 _ hk1.le hσ
  obtain ⟨hF, -, -⟩ := hstep hk1 (hrb z k1)
  have hpipe : d.site.pipe = true := by rw [hs]; rfl
  obtain ⟨ns', -, hF', hu⟩ := TraceScanMma.mfits_elim (TraceScanMma.pipe_early hpipe).1 hF
  obtain ⟨hB, -⟩ := TraceScanMma.blocks_eq hp hF' (TraceScanMma.piS_pipe hpipe) (hu hpipe)
  have hB' : Mma.Bs p L z d.v = TraceScanMma.mmaBlocks p L z := by
    simp only [Mma.Bs, TraceScanMma.mmaBlocks, hB]
  have hq : 60 ≤ d.site.ord ∧ d.site.ord < 100 := by
    rw [hs]; rcases hc10 with rfl | rfl <;> decide
  have htail := hQ.1.tail hq
  rw [hB'] at htail
  -- the K/V releases before the commit
  have hn := hQ.1
  rw [hs] at hn
  have hrel : ∀ t : Fin 3, commits L X z k1 (.kvEmpty t) = Mma.ringCount (2 * r + 2) t.val := by
    intro t
    rw [TraceMma.commits_cnt, hn.com]
    have hy := t.isLt
    show Mma.commitAt (Mma.Site.cm c).ord r (56 + 8 * t.val) = _
    have h1 : 56 + 8 * t.val ≠ 80 := by omega
    have h2 : 56 + 8 * t.val ≠ 88 := by omega
    have h3 : 56 + 8 * t.val ≠ 16 := by omega
    have h4 : 56 + 8 * t.val ≠ 24 := by omega
    have h5 : 56 + 8 * t.val ≠ 144 := by omega
    have h6 : 56 + 8 * t.val ≠ 152 := by omega
    have hr : 56 ≤ 56 + 8 * t.val ∧ 56 + 8 * t.val < 80 ∧ (56 + 8 * t.val) % 8 = 0 := by omega
    have hy' : (56 + 8 * t.val - 56) / 8 = t.val := by omega
    simp only [Mma.commitAt, h1, h2, h3, h4, h5, h6, hr, hy', ↓reduceIte, and_self]
    rcases hc10 with rfl | rfl <;> simp [Mma.ringRel, Mma.ringCount, Mma.pq, Mma.Site.ord] <;> omega
  -- a release, hence an MMA, hence the CTA's tile
  have hfirst : 0 + 1 ≤ ((X.tr z).take k1).countP
      (commitsTo ((Mb.kvEmpty 0).loc L (cta L z))) := by
    have e := hrel 0
    simp only [Mma.ringCount, Fin.val_zero] at e
    have e2 : commits L X z k1 (.kvEmpty 0) =
        ((X.tr z).take k1).countP (commitsTo ((Mb.kvEmpty 0).loc L (cta L z))) := rfl
    omega
  obtain ⟨i0, e0, -, he0, hpe0, -⟩ := V5.Core.exists_nthEv hfirst
  obtain ⟨sp0, hk0, hmb0⟩ := Protocol.commitsTo_kind hpe0
  obtain ⟨pc0, kd0⟩ := e0
  simp only at hk0
  subst hk0
  obtain ⟨k0', hk0', st0, u0, hU0⟩ := hKS hz he0 hmb0 0
  obtain ⟨t, hTt⟩ : ∃ t, Thread.tileMap p L (cta L z) = some t := by
    rcases hU0 with ⟨hq0, -⟩ | ⟨hq0, -⟩
    · obtain ⟨pcq, da, db, heq⟩ := hq0.issue
      exact hVt.mma_tile (i := (z, _)) ⟨pcq, heq⟩
    · obtain ⟨pcq, db, heq⟩ := hq0.issue
      exact hVt.mma_tile (i := (z, _)) ⟨pcq, heq⟩
  have hbt := hMB z t hz hTt
  have hpos := (Thread.tileOk hp hTt).2.blocks
  have hrn : r + 1 = t.n := by omega
  -- the copy's packet is one of the tile's uses
  have hyc : cta L y = cta L z := by rw [hzc, hhc]
  have hTy : Thread.tileMap p L (cta L y) = some t := by rw [hyc]; exact hTt
  have hkv := (hVl.kv_src hyl hy hc rfl t hTy).1
  set n := kvPackets L X y jc with hnd
  have hl := ht.ld.kv_dst hyl hy hc rfl l hcov
  set s := slot n with hsd
  have hn2 : n < 2 * r + 2 := by omega
  have hcnt : n / 3 + 1 ≤
      ((X.tr z).take k1).countP (commitsTo ((Mb.kvEmpty s).loc L (cta L z))) := by
    have e := hrel s
    have e2 : commits L X z k1 (.kvEmpty s) =
        ((X.tr z).take k1).countP (commitsTo ((Mb.kvEmpty s).loc L (cta L z))) := rfl
    rw [← e2, e]
    simp only [Mma.ringCount, hsd, slot]
    omega
  obtain ⟨i2, e2, -, he2, hpe2, hc2⟩ := V5.Core.exists_nthEv hcnt
  obtain ⟨sp2, hk2, hmb2⟩ := Protocol.commitsTo_kind hpe2
  obtain ⟨pc2, kd2⟩ := e2
  simp only at hk2
  subst hk2
  obtain ⟨k', -, q, idx, hUq, hq3, hqc, hr⟩ := hK hz he2 hmb2 (by rw [← hyc]; exact hl)
  have hqn : q = n := by
    have : commits L X z i2 (.kvEmpty s) = n / 3 := hc2
    rw [this] at hqc
    simp only [hsd, slot] at hq3
    omega
  subst hqn
  exact ⟨z, k', idx, hyc.symm, hUq, hr⟩

section Orders
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (htr : Frame.Tracked (ctl p L) X) (hrecv : TraceMma.MmaRecv L X) (ha : AsyncFacts L m X)
include hp hX ht htr hrecv ha

/-- **`LoadOrdersRest.row_mma`**: a row copy and an MMA's read of a byte are ordered by the K/V
ring. -/
theorem row_mma {y jc pc g k idx : Nat} {sp : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l) (_hg : IsMma L g)
    (hr : AsyncCovers X (g, k) (.mmaRead true idx) l) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.mmaRead true idx)) ∨
      modelCausality L X l (.async (g, k) (.mmaRead true idx)) (.async (y, jc) (.write .copy)) := by
  have hy' := Frame.lt_of_get hX hc
  obtain ⟨hg', -, q, d, s, acc, mask, hU, -, -, -, hq⟩ := mma_read hp hX ht hr
  have hd := ht.ld.kv_dst hy' hy hc rfl l hcov
  obtain ⟨hcc, hst⟩ := slot_eq hq hd
  have hs : q % 3 = kvPackets L X y jc % 3 := congrArg Fin.val hst
  rcases Nat.lt_or_ge (q / 3) (kvPackets L X y jc / 3) with h | h
  · exact .inr ⟨.inl ⟨hg', hy', hcc⟩, .direct
      (read_copy hp hX ht htr hrecv ha hy hc hcov hcc hU hs h hr)⟩
  · exact .inl ⟨.inl ⟨hy', hg', hcc.symm⟩, .direct
      (copy_read hp hX ht htr hrecv ha hy hc hcov hcc hU hs h hr)⟩

set_option maxRecDepth 4000 in
/-- A copy of a later packet of a slot: a copy of an earlier packet is before it, through an MMA
read of the byte in between. -/
theorem copy_copy (hK : KvReleaseReads L X) {y jc pc y' jc' pc' : Nat}
    {sp sp' : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y) (hy2 : IsLd L y')
    (hc : At X y jc ⟨pc, .copy sp⟩) (hc' : At X y' jc' ⟨pc', .copy sp'⟩)
    (hcov : sp.dst.Covers l) (hcov' : sp'.dst.Covers l) (hcta : cta L y = cta L y')
    (hs : kvPackets L X y jc % 3 = kvPackets L X y' jc' % 3)
    (hlt : kvPackets L X y jc / 3 < kvPackets L X y' jc' / 3) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) := by
  have hyl := Frame.lt_of_get hX hc
  have hyl' := Frame.lt_of_get hX hc'
  set n := kvPackets L X y jc with hn
  set n' := kvPackets L X y' jc' with hn'
  set c := cta L y' with hcd
  have hcl := Protocol.cta_lt' hyl'
  obtain ⟨a, hya⟩ := Protocol.kvProd_of hp hy2
  let R := Protocol.kvRing hp hX ht (Protocol.loadExtra ht) ha.spin (slot n') c
  have hpl := (copy_slots hp hX htr hy2 hc' (slot n')).2
  have hpk : n' / 3 + 1 ≤ okPolls ((Mb.kvEmpty (slot n')).loc L c) ((X.tr y').take jc') := by
    have e : polls L X y' jc' (.kvEmpty (slot n')) =
        okPolls ((Mb.kvEmpty (slot n')).loc L c) ((X.tr y').take jc') := rfl
    rw [← e, hpl]
    simp only [TraceLoader.cnt]
    omega
  have hlt2 : n' / 3 - 1 + 1 < okPolls R.E (X.tr (R.prod a)) := by
    change _ < okPolls ((Mb.kvEmpty (slot n')).loc L c) (X.tr (Protocol.kvProd L c a))
    rw [← hya]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by omega) hpk) (Protocol.countP_take_le_all _ _ jc')
  obtain ⟨hSE, -⟩ := R.empty_observes hX (a := a) hlt2 0
  have N := Protocol.notifyObj hp hX ht (Protocol.commitFam_kv (slot n')) c
  obtain ⟨-, pcc, spc, hgetc, hmb, -, hcntc⟩ := N.S_rec hSE
  obtain ⟨hz, hzc, -⟩ := Protocol.elLane_cta (X := X) hp hcl (w := 12) (by decide)
  set z := Protocol.elLane L X c 12 with hzd
  have hl' := ht.ld.kv_dst hyl' hy2 hc' rfl l hcov'
  obtain ⟨k', hk', q, idx, hU, hq3, hqc, hr⟩ :=
    hK hz hgetc (by rw [hmb, hzc]) (by rw [hzc]; exact hl')
  have hqu : q / 3 = n' / 3 - 1 := by
    rw [hqc]
    show ((X.tr z).take _).countP _ = _
    rw [hzc]; exact hcntc
  have hzy : cta L z = cta L y := hzc.trans hcta.symm
  have hzy' : cta L z = cta L y' := hzc
  have h1 := copy_read hp hX ht htr hrecv ha hy hc hcov hzy hU (by simp only at hq3; omega)
    (by omega) hr
  obtain ⟨w, sc, hob, hsc, hb⟩ := release_obs hp hX ht htr hrecv ha hy2 hc' hzy' hU
    (by simp only at hq3; omega) (by omega)
  obtain ⟨-, -, q2, d, s, acc, mask, -, hmi, hbl, hidx, -⟩ := mma_read hp hX ht hr
  obtain ⟨c', hspec⟩ := Protocol.spec128_of hX ht hmi
  have hpres : X.AsyncPresent (z, k') (.mmaRead true idx) :=
    PairTmaRing.mmaRead_present hX (hob _ (.inl rfl)) hmi (isB := true) hbl
      (lt_of_lt_of_eq hidx (Tm.opBytes hspec _).symm)
  exact ⟨.inl ⟨hyl, hyl', hcta⟩, .tail (.direct h1) hpres
    ⟨hr, copy_covers hX hc' hcov', .inl ⟨w, .inr ⟨sc, hob _ (.inr ⟨_, _, rfl⟩), hsc⟩, hb⟩⟩⟩

/-- **`LoadOrdersRest.row_row`**: two row copies of a byte are ordered by the K/V ring (copies of
one packet write different bytes). -/
theorem row_row (hK : KvReleaseReads L X) {y jc pc y' jc' pc' : Nat}
    {sp sp' : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y) (hy2 : IsLd L y')
    (hc : At X y jc ⟨pc, .copy sp⟩) (hc' : At X y' jc' ⟨pc', .copy sp'⟩)
    (hcov : sp.dst.Covers l) (hcov' : sp'.dst.Covers l) (hne : (y, jc) ≠ (y', jc')) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) ∨
      modelCausality L X l (.async (y', jc') (.write .copy)) (.async (y, jc) (.write .copy)) := by
  have hyl := Frame.lt_of_get hX hc
  have hyl' := Frame.lt_of_get hX hc'
  obtain ⟨hcta, hst⟩ := slot_eq (ht.ld.kv_dst hyl hy hc rfl l hcov)
    (ht.ld.kv_dst hyl' hy2 hc' rfl l hcov')
  have hs : kvPackets L X y jc % 3 = kvPackets L X y' jc' % 3 := congrArg Fin.val hst
  rcases Nat.lt_trichotomy (kvPackets L X y jc) (kvPackets L X y' jc') with h | h | h
  · exact .inl (copy_copy hp hX ht htr hrecv ha hK hy hy2 hc hc' hcov hcov' hcta hs (by omega))
  · exact (hne (ht.ld.kv_unique hyl hyl' hy hy2 hcta hc hc' h hcov hcov')).elim
  · exact .inr (copy_copy hp hX ht htr hrecv ha hK hy2 hy hc' hc hcov' hcov hcta.symm hs.symm
      (by omega))

/-- **`CopyUses.kv`** (CR-7.O11, K/V half) from the use of every packet. -/
theorem copyUses_kv (hU : KvUsed L X) {y jc pc l h j pcw par acq sc} {sp : AsyncCopy.Spec}
    {sto : Fin 2} (hy : IsLd L y) (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l)
    (hh : h < L.threads) (hcr : IsCorr L h) (hhc : cta L h = cta L y)
    (hw : At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩) :
    (∃ b, X.Intent (.async (y, jc) (.write .copy)) b true ∧ b.Covers l) ∧
    ∃ z k d sp1 acc mask idx, cta L z = cta L y ∧ X.MmaIssue (z, k) d sp1 acc mask ∧
      idx < 4096 ∧ sp1.byteLoc .b idx = some l ∧
      modelCausality L X l (.async (y, jc) (.write .copy)) (.async (z, k) (.mmaRead true idx)) := by
  have hyl := Frame.lt_of_get hX hc
  obtain ⟨b, w, hi, hb⟩ := copy_covers hX hc hcov
  have hw' : w = true := hi.1
  subst hw'
  refine ⟨⟨b, hi, hb⟩, ?_⟩
  obtain ⟨z, k, idx, hzc, hUz, hr⟩ := hU hy hc hcov hh hcr hhc hw
  obtain ⟨hz, -, q, d, s, acc, mask, -, hmi, hbl, hidx, -⟩ := mma_read hp hX ht hr
  refine ⟨z, k, d, s, acc, mask, idx, hzc, hmi, hidx, hbl, .inl ⟨hyl, hz, hzc.symm⟩, .direct ?_⟩
  exact copy_read hp hX ht htr hrecv ha hy hc hcov hzc hUz rfl le_rfl hr

/-! ## The sources of the K/V operand bytes (`OperandSources`, B operand) -/

set_option maxRecDepth 4000 in
/-- **Every K/V operand byte of an MMA has a visible row copy**: the copy of the use's packet by
the lane of the byte's row chunk, observed through the K/V-full hand-off. -/
theorem kv_copy_exists {z k q d idx : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {l : Loc} (hU : MmaUse L X z k q) (hi : X.MmaIssue (z, k) d s acc mask)
    (hb : s.byteLoc .b idx = some l) :
    ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = cta L z ∧
      At X y jc ⟨pc, .copy sp⟩ ∧ kvPackets L X y jc = q ∧ sp.dst.Covers l ∧
      (X.async.copies (y, jc)).writeBytes = some bs := by
  obtain ⟨pcm, d', s', acc', mask', hme⟩ := hU.event
  have hz := Frame.lt_of_get hX hme
  have hm : IsMma L z := ht.mma.mma_role hz hme rfl
  obtain ⟨-, hcl⟩ := use_b hp hU hi hb
  obtain ⟨hsp, hlc, hin | ⟨hin, -⟩⟩ := hcl
  swap
  · cases hin
  simp only [Sh.base, Sh.size] at hin
  set c := cta L z with hcd
  have hcg := Protocol.cta_lt' hz
  have hzl := mma_lane hX ht hme
  obtain ⟨hP, -⟩ := use_slot hp hX htr hrecv hz hm hU
  -- the lane of the byte's row chunk
  set off := l.addr - (L.sharedBase + 68608 + 32768 * (q % 3)) with hoff
  have hr8 : off % 1024 / 128 < 8 := by omega
  have hc8 : off % 128 / 16 < 8 := by omega
  obtain ⟨hsw, ht64⟩ := swOff_cover _ hr8 _ hc8
  set t := 8 * (off % 1024 / 128) + ((off % 128 / 16) ^^^ (off % 1024 / 128)) with htd
  let a : Fin 64 := ⟨t, ht64⟩
  obtain ⟨hy', hyc, hy⟩ := Protocol.kvProd_facts hp hcg a
  set y := Protocol.kvProd L c a with hyd
  let R := Protocol.kvRing hp hX ht (Protocol.loadExtra ht) ha.spin (slot q) c
  have hpk : q / 3 + 1 ≤ okPolls ((Mb.kvFull (slot q)).loc L c) ((X.tr z).take k) := hP
  have hlt : q / 3 < okPolls ((Mb.kvFull (slot q)).loc L c) (X.tr z) :=
    lt_of_lt_of_le (Nat.lt_of_succ_le hpk) (Protocol.countP_take_le_all _ _ k)
  have hlt' : q / 3 < okPolls R.F (X.tr (R.cons 0)) := by
    change q / 3 < okPolls ((Mb.kvFull (slot q)).loc L c) (X.tr (Protocol.elLane L X c 12))
    rw [← hzl]; exact hlt
  obtain ⟨hS, hU'⟩ := R.full_observes hX (b := 0) hlt' a
  obtain ⟨-, ⟨pcA, hgetA⟩, hcntA, harr⟩ :=
    NoInc.S_rec (Protocol.kvFullObj hp hX ht (slot q) c) hS
  set op := NoInc.op X ((Mb.kvFull (slot q)).loc L c) (Protocol.kvProd L c) a (q / 3) with hop
  have hop1 : op.1 = y := rfl
  have hgetA' : At X y op.2 ⟨pcA, .asyncArrive ((Mb.kvFull (slot q)).loc L (cta L y)) true⟩ := by
    rw [hyc]; exact hgetA
  obtain ⟨hsl, hcps, hao⟩ := arrive_slots hp hX htr ht hy hgetA'
  have hcnt' : arriveOns L X y op.2 (.kvFull (slot q)) = q / 3 := by
    show ((X.tr y).take op.2).countP _ = _
    rw [hyc]; exact hcntA
  rw [hcnt'] at hao
  have hP' : kvPackets L X y op.2 = q := by
    simp only [TraceLoader.cnt] at hao hsl
    omega
  rw [hP'] at hcps
  -- the copy of the chunk
  set nc := 32 * q + 2 * (off % 16384 / 1024) + off / 16384 with hnc
  have hcpn : nc + 1 ≤ ((X.tr y).take op.2).countP isCopy := by
    have : copies X y op.2 = ((X.tr y).take op.2).countP isCopy := rfl
    rw [← this, hcps]; omega
  obtain ⟨jc, e, hjc, hge, hpe, hcnte⟩ := V5.Core.exists_nthEv hcpn
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isCopy, Bool.false_eq_true] at hpe
  rename_i sp
  obtain ⟨b, hw⟩ := TraceLoader.ld_wOf hy
  have hq := TraceLoader.in_role hp hX htr hw hge (by intros; simp)
    (TraceLoader.not_start rfl (by intros; simp) (by intros; simp) (by intros; simp) (by simp)
      (by simp))
  obtain ⟨n2, i2, c2, hloc, hsz, hn2, hcp2, -⟩ := TraceLoader.copy_at hp hX hq hge rfl
  have hcp2' : copies X y jc = nc := hcnte
  have hi2 := i2.isLt
  have hc2 := c2.isLt
  have hn2q : n2 = q := by omega
  have hi2v : i2.val = off % 16384 / 1024 := by omega
  have hc2v : c2.val = off / 16384 := by omega
  subst hn2q
  have hyb : y % L.block = 448 + t := by
    show (c * L.block + 448 + t) % L.block = 448 + t
    rw [hp.block]
    omega
  have hcov : sp.dst.Covers l := by
    unfold Acc.Covers Loc.InRange
    rw [hloc, hsz]
    simp only [TraceLoader.cpAddr, hyb, swOff_448, hsw, hi2v, hc2v]
    refine ⟨hsp, by rw [hlc, hyc], ?_, ?_⟩ <;> omega
  -- the copy is tracked by the observed arrive-on
  have hjc' : jc < op.2 := hjc
  have htrack : AsyncCopy.TracksCpAsync X (y, jc) op :=
    ⟨rfl, hjc', ⟨sp, ⟨pc, hge⟩, ht.ring.copy_group hy' hge rfl⟩, _, true, ⟨pcA, hgetA⟩⟩
  have hwp : X.AsyncPresent (y, jc) (.write .copy) := (hX.tma.2.2.2 _ harr).2 _ htrack
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hwp
  exact ⟨y, jc, pc, sp, bs, hy', hy, hyc, hge, hn2, hcov, hbs⟩

theorem kv_source {z k q d idx : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} (hU : MmaUse L X z k q) (hi : X.MmaIssue (z, k) d s acc mask)
    (hb : s.byteLoc .b idx = some l) :
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
      ByteCausality L X l w (.async (z, k) (.mmaRead true idx)) := by
  obtain ⟨y, jc, pc, sp, bs, hy', hy, hyc, hge, hn2, hcov, hbs⟩ :=
    kv_copy_exists hp hX ht htr hrecv ha hU hi hb
  obtain ⟨pcm, d', s', acc', mask', hme⟩ := hU.event
  have hz := Frame.lt_of_get hX hme
  have hr : AsyncCovers X (z, k) (.mmaRead true idx) l :=
    Protocol.mma_covers hi (isB := true) (by simpa using hb)
  have hcta : cta L z = cta L y := hyc.symm
  refine ⟨.async (y, jc) (.write .copy), sp.dst, bs,
    ⟨sp, ⟨pc, hge⟩, (actualCopyShape hX ⟨pc, hge⟩).whole, rfl, hbs⟩, hcov,
    .direct ⟨.inl ⟨hy', hz, hcta.symm⟩, .direct ?_⟩⟩
  exact copy_read hp hX ht htr hrecv ha hy hge hcov hcta hU (by rw [hn2]) (by rw [hn2]) hr

omit htr hrecv ha in
/-- The slot and CTA of a copy and an MMA read of one byte, by the MMA's ring use. -/
theorem read_slot {y jc pc g k idx n : Nat} {sp : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l) (hU : MmaUse L X g k n)
    (hr : AsyncCovers X (g, k) (.mmaRead true idx) l) :
    g < L.threads ∧ y < L.threads ∧ cta L g = cta L y ∧ n % 3 = kvPackets L X y jc % 3 := by
  have hy' := Frame.lt_of_get hX hc
  obtain ⟨hg', -, -, d, s, acc, mask, -, hi, hb, -⟩ := mma_read hp hX ht hr
  obtain ⟨-, hq⟩ := use_b hp hU hi hb
  obtain ⟨hcc, hst⟩ := slot_eq hq (ht.ld.kv_dst hy' hy hc rfl l hcov)
  exact ⟨hg', hy', hcc, congrArg Fin.val hst⟩

/-- **`Values.KvOrders`** from the K/V hand-offs (`copy_copy` through `KvReleaseSteps`). -/
theorem kvOrders (hK : KvReleaseSteps L X) : Values.KvOrders L X where
  exists_copy hi hb hU := kv_copy_exists hp hX ht htr hrecv ha hU hi hb
  copy_copy {y jc pc sp y' jc' pc' sp' l} hy hy2 hc hc' hcov hcov' hlt := by
    have hyl := Frame.lt_of_get hX hc
    have hyl' := Frame.lt_of_get hX hc'
    obtain ⟨hcta, hst⟩ := slot_eq (ht.ld.kv_dst hyl hy hc rfl l hcov)
      (ht.ld.kv_dst hyl' hy2 hc' rfl l hcov')
    have hs : kvPackets L X y jc % 3 = kvPackets L X y' jc' % 3 := congrArg Fin.val hst
    exact copy_copy hp hX ht htr hrecv ha (kvReleaseReads hp hK) hy hy2 hc hc' hcov hcov' hcta
      hs (by omega)
  copy_read hy hc hcov hU hr hle := by
    obtain ⟨hg', hy', hcc, hs⟩ := read_slot hp hX ht hy hc hcov hU hr
    exact ⟨.inl ⟨hy', hg', hcc.symm⟩, .direct
      (copy_read hp hX ht htr hrecv ha hy hc hcov hcc hU hs (by omega) hr)⟩
  read_copy hy hc hcov hU hr hlt := by
    obtain ⟨hg', hy', hcc, hs⟩ := read_slot hp hX ht hy hc hcov hU hr
    exact ⟨.inl ⟨hg', hy', hcc⟩, .direct
      (read_copy hp hX ht htr hrecv ha hy hc hcov hcc hU hs (by omega) hr)⟩

/-- **`Progress.OperandSources`**: the K/V bytes from the row copies (`kv_source`), the Q bytes
from the Q tensor loads (`QWrites`, ordered by the Q-full hand-off `Protocol.q_read`). -/
theorem operandSources (hQ : QWrites L X) : Progress.OperandSources L X := by
  rintro ⟨z, k⟩ d s acc mask hi - isB idx l hf
  rcases hf with ⟨d', s', acc', mask', hi', hb⟩ | ⟨c, -, -, ⟨pc, he⟩, -⟩
  swap
  · exact (ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl).elim
  obtain ⟨pc, he⟩ := id hi'
  have hz := Frame.lt_of_get hX he
  have hm : IsMma L z := ht.mma.mma_role hz he rfl
  obtain ⟨st, hst, u, j, h | h⟩ := ht.mma.mma hz hm he rfl
  · cases isB with
    | true =>
      exact kv_source hp hX ht htr hrecv ha (q := 2 * u) ⟨st, u, j, .inl ⟨h, rfl⟩⟩ hi' hb
    | false =>
      obtain ⟨g', k', pc', al, x, y, w, sp, stq, a, bs, hstq, hget, hmb, hwl, hmw, hcov⟩ :=
        hQ hst h hi' hb
      refine ⟨_, a, bs, hmw, hcov, .direct ?_⟩
      have hlc : l.cta = cta L z := by
        obtain ⟨pcq, da, db, heq⟩ := h.issue
        obtain ⟨ha', -⟩ := h.descs hi'
        rw [he] at heq
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at heq
        obtain ⟨-, -, rfl, -, -⟩ := heq
        have hsb := sb_mod hp
        have hidx : idx < 4096 := by
          by_contra hn
          have hv := Tm.qkDsc_valid
          unfold TcMma.OperandSpec.byteLoc at hb
          simp [Tm.qkDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv
          omega
        obtain ⟨off, -, hl⟩ := Tm.qk_a_byteLoc
          (s := ⟨Tm.qkDsc, da, db, z / L.block, z / L.block, none, {}⟩) (c := z / L.block)
          (base := L.sharedBase + 3072 + 32768 * st + 16384 * (j.val / 4)) (j := j.val % 4)
          rfl rfl rfl (by simpa [Tm.qkA] using ha') (Nat.mod_lt _ (by decide)) (by omega) hidx
        cases Option.some.inj (hl.symm.trans hb)
        rfl
      subst hstq
      exact Protocol.q_read hp hX ht (Protocol.loadExtra ht) ha.spin (Protocol.loadPlaces ht)
        hget hwl hmb h (Protocol.mma_covers hi' (isB := false) (by simpa using hb)) hlc
  · cases isB with
    | true =>
      exact kv_source hp hX ht htr hrecv ha (q := 2 * u + 1) ⟨st, u, j, .inr ⟨h, rfl⟩⟩ hi' hb
    | false =>
      exfalso
      obtain ⟨pcq, db, heq⟩ := h.issue
      rw [he] at heq
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at heq
      obtain ⟨-, -, rfl, -, -⟩ := heq
      unfold TcMma.OperandSpec.byteLoc at hb
      simp [Tm.pvDsc] at hb

/-- **`Values.KvOrders`** with the release steps discharged (`kvReleaseSteps`). -/
theorem kvOrders' : Values.KvOrders L X :=
  kvOrders hp hX ht htr hrecv ha (kvReleaseSteps hp hX ht htr)

/-- **`LoadOrdersRest.row_row`** with the release steps discharged. -/
theorem row_row' {y jc pc y' jc' pc' : Nat} {sp sp' : AsyncCopy.Spec} {l : Loc} (hy : IsLd L y)
    (hy2 : IsLd L y') (hc : At X y jc ⟨pc, .copy sp⟩) (hc' : At X y' jc' ⟨pc', .copy sp'⟩)
    (hcov : sp.dst.Covers l) (hcov' : sp'.dst.Covers l) (hne : (y, jc) ≠ (y', jc')) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) ∨
      modelCausality L X l (.async (y', jc') (.write .copy)) (.async (y, jc) (.write .copy)) :=
  row_row hp hX ht htr hrecv ha (kvReleaseReads hp (kvReleaseSteps hp hX ht htr)) hy hy2 hc hc'
    hcov hcov' hne

/-- **`Progress.OperandSources`** from the value facts (`qWrites`). -/
theorem operandSources' {T : TileMap} {D : Nat → RowData} (hT : TileCover p L T)
    (hV : ValueFacts p L X T D) : Progress.OperandSources L X :=
  operandSources hp hX ht htr hrecv ha (qWrites hp hX ht ha hT hV.ld hV.tile)

/-- **`CopyUses.kv`** from the facts layer's loader ledgers, the value facts and the MMA warp's
block count (`kvUsed`). -/
theorem copyUses_kv' (hll : Facts.LdLedgers p L X) (hVl : LdValues p L X (Thread.tileMap p L))
    (hVt : TileFacts L X (Thread.tileMap p L))
    {y jc pc l h j pcw par acq sc} {sp : AsyncCopy.Spec} {sto : Fin 2} (hy : IsLd L y)
    (hc : At X y jc ⟨pc, .copy sp⟩) (hcov : sp.dst.Covers l) (hh : h < L.threads)
    (hcr : IsCorr L h) (hhc : cta L h = cta L y)
    (hw : At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩) :
    (∃ b, X.Intent (.async (y, jc) (.write .copy)) b true ∧ b.Covers l) ∧
    ∃ z k d sp1 acc mask idx, cta L z = cta L y ∧ X.MmaIssue (z, k) d sp1 acc mask ∧
      idx < 4096 ∧ sp1.byteLoc .b idx = some l ∧
      modelCausality L X l (.async (y, jc) (.write .copy)) (.async (z, k) (.mmaRead true idx)) :=
  copyUses_kv hp hX ht htr hrecv ha (kvUsed hp hX ht htr hll hVl hVt) hy hc hcov hh hcr
    hhc hw

end Orders

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.KV

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders
open PTX PTX.V5 Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The K/V and Bias load orders** (`LoadOrdersRest`), given the Bias readers' facts
(`Bias.biasReaders`). -/
theorem loadOrdersRest (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) (hll : Facts.LdLedgers p L X)
    (hR : Bias.BiasReaders L X) : Protocol.LoadOrdersRest L X :=
  have htr := (Facts.sched_core hp hX hll).1
  have hrecv := KV.mmaRecv_of hp hX hll
  { row_row := KV.row_row' hp hX ht htr hrecv ha
    row_mma := KV.row_mma hp hX ht htr hrecv ha
    bias_tma := Bias.biasTma hp hX ht ha.spin htr
    bias_rd := Bias.biasRd hp hX ht ha.spin htr hR }

/-- **The copies' operand uses** (`CopyUses`). -/
theorem copyUses (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hmem : MemEvents p L X) (ha : AsyncFacts L m X)
    (hll : Facts.LdLedgers p L X) (hVl : LdValues p L X (Thread.tileMap p L))
    (hVt : TileFacts L X (Thread.tileMap p L)) : Protocol.CopyUses L X :=
  have htr := (Facts.sched_core hp hX hll).1
  { kv := KV.copyUses_kv' hp hX ht htr (KV.mmaRecv_of hp hX hll) ha hll hVl hVt
    q := Bias.copyUses_q hp hX ht htr hmem ha }

/-- **No read touches the output regions.** -/
theorem outputReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hmem : MemEvents p L X) (hll : Facts.LdLedgers p L X)
    {D : Nat → RowData} (hV : ValueFacts p L X (Thread.tileMap p L) D)
    {r : AsyncCopy.Ref} {a : Acc} {l : Loc} (hi : X.Intent r a false) (hc : a.Covers l)
    (ho : p.oRegion.Contains l ∨ p.lseRegion.Contains l) : False :=
  have hs := Facts.sched_core hp hX hll
  Bias.output_reads' hp hX ht hs.1 hmem ⟨D, hV⟩ hs.2
    (fun hg hw he hsp => GlobLd.ldWordReads hp hX hs.1 hg hw he hsp) hi hc ho

/-- **The memory-order premises of assembly** (`Assembly.OrderPremises`), given the Bias readers'
facts (`Bias.biasReaders`). -/
theorem orderPremises (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hmem : MemEvents p L X) (ha : AsyncFacts L m X)
    (hll : Facts.LdLedgers p L X) {D : Nat → RowData}
    (hV : ValueFacts p L X (Thread.tileMap p L) D) (hR : Bias.BiasReaders L X) :
    Assembly.OrderPremises p L X where
  load := loadOrdersRest hp hX ht ha hll hR
  staging := copyUses hp hX ht hmem ha hll hV.ld hV.tile
  output_reads := outputReads hp hX ht hmem hll hV

/-- **The MMA operand sources** (`Progress.OperandSources`). -/
theorem operandSources (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) (hll : Facts.LdLedgers p L X)
    {D : Nat → RowData} (hV : ValueFacts p L X (Thread.tileMap p L) D) :
    Progress.OperandSources L X :=
  KV.operandSources' hp hX ht (Facts.sched_core hp hX hll).1 (KV.mmaRecv_of hp hX hll) ha
    (Thread.tileCover hp) hV

/-- **The correction lanes' final credit** (`Protocol.CorrFinalCredit`). -/
theorem corrFinalCredit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) (hll : Facts.LdLedgers p L X) :
    Protocol.CorrFinalCredit L X :=
  Final.corrFinalCredit hp hX ht (Facts.sched_core hp hX hll).1 ha

end PTX.Kernels.TmlFa4Fwd.Proof.Orders
