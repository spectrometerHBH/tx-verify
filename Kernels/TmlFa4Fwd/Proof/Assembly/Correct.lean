-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Progress.Descent
public import Kernels.TmlFa4Fwd.Proof.Top.Result
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoadLife
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmemReach
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.Time
import Lemmas.Kernel.Correct

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Assembly
open PTX PTX.V5 Iface Progress Protocol Thread PTX.Kernels.TmlFa4Fwd.Proof.Top
open PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX.V5.Domain (commitsTo)

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The Tensor Memory allocation word comes from lane zero's allocation, and the O-full hand-off
observes the CTA's completed MMAs. -/
private theorem tmemProtocol (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {T : TileMap} (hc : Contract p L m T) (htrack : Frame.Tracked (ctl p L) X) : TmemProto L X where
  o_observed := o_observed hp hX (hc.facts X hX) (oLast (hc.facts X hX))
  word_writer := by
    intro w a bs l hw hcovers hs hlo hhi
    have ht := hc.facts X hX
    obtain ⟨g, k, pc, bytes, href, hm, hcta, he⟩ :=
      alloc_write_origin hp hX ht (memFacts ht (hc.mem X hX)) hw.intent hcovers ⟨hs, hlo, hhi⟩
    have hg := Frame.lt_of_get hX he
    obtain ⟨j, rfl, hzero, ha⟩ := TraceMma.alloc_writer hp hX htrack hg hm he
    exact ⟨g, j, pc, .one, 512, href, hg, hm, hzero, hcta, ha⟩

/-- The MMA lane polls each Q-full object at most once, in stage order. -/
private theorem qLife (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) : QLife L X where
  q_one := by
    intro g k st hg hw
    by_contra h
    unfold polls pre at h
    obtain ⟨j, e, -, he, hP, hn⟩ := V5.Core.exists_nthEv (X := X) (g := g) (n := 1)
      (Nat.lt_of_not_ge h)
    have hz := (TraceMma.q_poll_prefix hp hX ht hw he hP).1
    change polls L X g j (.qFull st) = 1 at hn
    omega
  q_order := by
    intro g k hg hw h1
    unfold polls pre at h1
    obtain ⟨j, e, hj, he, hP, -⟩ := V5.Core.exists_nthEv (X := X) (g := g) (n := 0) h1
    have hn := (TraceMma.q_poll_prefix hp hX ht hw he hP).2 rfl
    exact hn.ge.trans (Time.take_countP_mono _ hj.le)

/-- If a CTA exits, the MMA lane issues the stage-1 release immediately after the intervening
election. -/
private theorem qEmptyNext (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hr : RingFacts L X) : QEmptyNext L X := by
  intro g k pc sp he hm hx
  obtain ⟨pcx, hxe⟩ := exit_at hx (Frame.lt_of_get hX he) rfl
  obtain ⟨hpc, pc', sp', hn, hm', hnone⟩ := TraceMma.q_empty_next hp hX ht hr he hm hxe
  refine ⟨hpc, k + 2, by omega, pc', sp', hn, hm', fun j h1 h2 => ?_⟩
  have hj : j = k + 1 := by omega
  exact hj ▸ hnone

/-- When an exited CTA issued an MMA, a correction lane passed both O-full polls. -/
private theorem corrPollsAtExit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htrack : Frame.Tracked (ctl p L) X) (ht : ThreadFacts L X)
    {g k : Nat} {e : Event} (he : At X g k e) (hmma : isMmaEv e = true)
    (hx : CtaExited L X (g / L.block)) :
    ∃ y, y < L.threads ∧ IsCorr L y ∧ cta L y = cta L g ∧
      ∀ st : Fin 2, 1 ≤ polls L X y ((X.tr y).length - 1) (.oFull st) := by
  have hg := Frame.lt_of_get hX he
  let y := Protocol.corrLane L (cta L g) (0 : Fin 128)
  have hyc : cta L y = cta L g := corrLane_cta hp _ _
  have hy := lane_lt hp hg hyc
  have hw := corrLane_corr hp (cta L g) (0 : Fin 128)
  obtain ⟨pcx, hxe⟩ := exit_at hx hy hyc
  have h13 : Iface.warp L y < 13 := by
    have : Iface.warp L y < 12 := hw.2
    omega
  have hbar := ht.sched.bar_exit hy h13 hxe
  unfold bars pre at hbar
  obtain ⟨i, ⟨pcb, kd⟩, hi, hbi, hkind, hcount⟩ :=
    V5.Core.exists_nthEv (X := X) (g := y) (n := 1) hbar
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true] at hkind
  case bar id cnt mode =>
    have hid : id = barTmem := of_decide_eq_true hkind
    subst id
    have hP := ht.corr.corr_end hy hg hw (ht.mma.mma_role hg he hmma) hyc hbi hcount he hmma
    have hmon := Time.take_countP_mono (X := X) (y := y)
      (okPoll ((Mb.oFull 0).loc L (cta L y))) hi.le
    exact ⟨y, hy, hw, hyc, TraceCorr.o_polls_on_exit hp hX htrack hw hxe (hP.trans hmon)⟩

/-- The correction lane's stage-0 poll observes the CTA's completed MMAs. -/
private theorem mmasSeen (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htrack : Frame.Tracked (ctl p L) X) (ht : ThreadFacts L X) (hT : TmemProto L X) :
    MmasSeen L X := by
  rintro ⟨g, k⟩ d s acc mask ⟨pc, he⟩ hx
  obtain ⟨y, hy, hcr, hyc, hP⟩ := corrPollsAtExit hp hX htrack ht he rfl hx
  obtain ⟨j, pcw, par, acq, sc, -, hwj, -⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (hP 0)
  have hmma : Tmem.Access.IsMma X (g, k) := ⟨d, s, acc, mask, pc, he⟩
  exact ⟨(y, j), acq, sc, hy, hyc, hT.o_observed hmma hy hcr hyc hwj⟩

/-- The correction lane observes the stage's O-full notification before its exit. -/
private theorem oCommitSeen (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htrack : Frame.Tracked (ctl p L) X) (ht : ThreadFacts L X)
    {g k pc : Nat} {sp : TcCommit.Spec} {st : Fin 2} {rank : Fin 16} {l : Loc}
    (hg : g < L.threads) (he : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.oFull st).loc L (cta L g)) (hrank : TcCommit.target sp rank = some l)
    (hx : CtaExited L X (g / L.block)) :
    Seen L X (.async (g, k) (.tcNotify rank)) (g / L.block) := by
  obtain ⟨i, -, e, hie, hmma⟩ := TraceMma.mma_before_o_commit hp hX htrack ht.ring hg he hm
  obtain ⟨y, hy, -, hyc, hP⟩ := corrPollsAtExit hp hX htrack ht hie hmma hx
  obtain ⟨j, pcj, par, acq, sc, -, hwj, -⟩ := MbarRing.UnitHandoff.exists_poll (X := X) (hP st)
  obtain ⟨k', pc', sp', rank', he', hm', htarget', -, -, hobs⟩ :=
    o_observes hp hX ht st hwj
  have hg' := RingsTmem.commit_lane hX ht hg he rfl
  rw [hyc, ← hg'] at he' hobs
  rw [hyc] at hm'
  have hk : k = k' := V5.Core.nthEv_unique (p := commitsTo ((Mb.oFull st).loc L (cta L g)))
    he (by simp [commitsTo, hm]) he' (by simp [commitsTo, hm'])
    ((RingsTmem.o_first hX ht he hm).trans (RingsTmem.o_first hX ht he' hm').symm)
  subst k'
  have hr : rank' = rank := Fin.ext
    ((rankZero ht hg he' rfl htarget').trans (rankZero ht hg he rfl hrank).symm)
  subst rank'
  exact ⟨(y, j), (Mb.oFull st).loc L (cta L y), acq, sc, hy, hyc, by rwa [hyc]⟩

/-- An exiting CTA's MMA lane polls P-full for every committed S-full round. Each such P-full
poll follows a softmax arrival that passed the corresponding S-full poll. -/
private theorem sCommitSeen (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htrack : Frame.Tracked (ctl p L) X) (ht : ThreadFacts L X)
    (hspin : RingsTmem.SpinAll X) {g k pc : Nat} {sp : TcCommit.Spec} {st : Fin 2}
    {rank : Fin 16} {l : Loc} (hg : g < L.threads) (he : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.sFull st).loc L (cta L g)) (hrank : TcCommit.target sp rank = some l)
    (hx : CtaExited L X (g / L.block)) :
    Seen L X (.async (g, k) (.tcNotify rank)) (g / L.block) := by
  obtain ⟨-, -, -, hw, -⟩ := RingsTmem.commit_info ht hg he rfl
  obtain ⟨pcx, hxe⟩ := exit_at hx hg rfl
  let u := commits L X g k (.sFull st)
  have hcount : u + 1 ≤ commits L X g ((X.tr g).length - 1) (.sFull st) :=
    count_lt_at he (by simp [commitsTo, hm]) (lt_exit he hxe nofun)
  have hP := hcount.trans (TraceMma.s_commits_le_polls_on_exit hp hX htrack hg hw hxe st)
  obtain ⟨j, pcj, par, acq, sc, -, hwj, hu⟩ := MbarRing.UnitHandoff.exists_poll (X := X) hP
  have hc := RingsTmem.cta_lt hg
  let y := RingsTmem.pProd L (cta L g) st.val (0 : Fin 256)
  have hypos : 128 * st.val < 512 := by have := st.isLt; omega
  obtain ⟨hy, hyc, hyt⟩ := RingsTmem.thread_of_tid hp hc hypos
  change y < L.threads at hy
  change cta L y = cta L g at hyc
  change tid L y = 128 * st.val at hyt
  have hys : IsSoft L y := by
    change tid L y / 32 < 8
    rw [hyt]
    have := st.isLt
    omega
  obtain ⟨i, hai, hsync⟩ := p_handoff hp hX ht hspin st hc
    g j pcj par acq sc u ⟨hg, rfl, hw⟩ hwj (by simpa using hu) y ⟨0, rfl⟩
  obtain ⟨rs, ⟨tx, cnt, pci, hei⟩, -⟩ := hsync
  rw [← hyc] at hei hai
  have hgate := ht.soft.p_gate hy hys hei rfl
  have hS : u + 1 ≤ polls L X y i (.sFull st) := by
    change arrs L X y i (.pFull st) = u at hai
    omega
  obtain ⟨w, pcw, pw, aw, sw, -, hww, hwcnt⟩ := MbarRing.UnitHandoff.exists_poll (X := X) hS
  obtain ⟨k', pc', sp', rank', he', hm', htarget', hcnt', -, hobs⟩ :=
    s_observes hp hX ht hspin st hww hwcnt
  have hg' := RingsTmem.commit_lane hX ht hg he rfl
  rw [hyc, ← hg'] at he' hobs hcnt'
  rw [hyc] at hm'
  have hk : k = k' := V5.Core.nthEv_unique (p := commitsTo ((Mb.sFull st).loc L (cta L g)))
    he (by simp [commitsTo, hm]) he' (by simp [commitsTo, hm'])
    hcnt'.symm
  subst k'
  have hr : rank' = rank := Fin.ext
    ((rankZero ht hg he' rfl htarget').trans (rankZero ht hg he rfl hrank).symm)
  subst rank'
  exact ⟨(y, w), (Mb.sFull st).loc L (cta L y), aw, sw, hy, hyc, by rwa [hyc]⟩

/-- The role facts and the second P-full handshake supply the rest of the Tensor Memory facts
once the read cells are covered by the corresponding MMA rounds. -/
theorem tcExtra (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hspin : RingsTmem.SpinAll X) (hc : TcCorrCoverage L X) :
    TcExtra L X where
  toTcCorrCoverage := hc
  mma_role := by
    rintro ⟨g, i⟩ d s acc mask ⟨pc, he⟩
    exact ht.mma.mma_role (Frame.lt_of_get hX he) he rfl
  tc_one := ht.mma.tc_one
  tc_role := by
    intro g i a vals sh h
    rcases h with ⟨pc, he⟩ | ⟨pc, he⟩
    all_goals
      have hg := Frame.lt_of_get hX he
      have hr := (ht.sched.ldst hg he rfl).1
      exact ⟨hg, hr.elim (fun h => by unfold IsSoft at h; omega) And.right⟩
  tc_shape := by
    rintro ⟨g, i⟩ a vals sh (⟨pc, he⟩ | ⟨pc, he⟩)
    · exact ht.sched.ldst_shape (Frame.lt_of_get hX he) (.inl he)
    · exact ht.sched.ldst_shape (Frame.lt_of_get hX he) (.inr he)
  soft_cover := softMmaCover hp hX ht hspin
  soft_ld := ht.soft.ld_round
  soft_st := ht.soft.st_round
  soft_ld_st := ht.soft.ld_st
  soft_st_one := ht.soft.st_one
  corr_ld := ht.corr.ld_round
  corr_st := ht.corr.st_round
  corr_ld_st := ht.corr.ld_st
  corr_st_one := ht.corr.st_one
  qk_acc := ht.mma.qk_acc
  pv_acc := ht.mma.pv_acc
  soft_low := ht.soft.low
  soft_high := ht.soft.high
  elected := by
    intro h u f hh hw hf hc hp2
    obtain ⟨b, mask, inst, hb, hu, -⟩ := p2_barrier hp hX ht hspin (p2Extra ht) hh hw hf hc hp2
    exact ⟨b, mask, inst, hb, hu⟩

private theorem allocWriteUnique (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (htrack : Frame.Tracked (ctl p L) X)
    (ht : ThreadFacts L X) {g i pc a bs h j pc' a' bs'} (hmg : IsMma L g) (hmh : IsMma L h)
    (he : At X g i ⟨pc, .wr a bs⟩) (he' : At X h j ⟨pc', .wr a' bs'⟩)
    (hcta : cta L g = cta L h) : (g, i) = (h, j) := by
  have hg := Frame.lt_of_get hX he
  have hh := Frame.lt_of_get hX he'
  obtain ⟨k, rfl, hgl, ha⟩ := TraceMma.alloc_writer hp hX htrack hg hmg he
  obtain ⟨k', rfl, hhl, ha'⟩ := TraceMma.alloc_writer hp hX htrack hh hmh he'
  have hLane : g = h := (lane0_eq hp hmg hgl).trans (hcta ▸ lane0_eq hp hmh hhl).symm
  subst h
  rw [alloc_index (tmemFacts ht) hg ha ha']

/-- The allocation word and statistics words are ordered by their respective hand-offs. -/
private theorem sharedOrders (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htrack : Frame.Tracked (ctl p L) X) (ht : ThreadFacts L X)
    (hm : MemFacts p L X) (hspin : RingsTmem.SpinAll X) : SharedOrders L X where
  alloc_once hmg hmh he he' _ _ hcta := allocWriteUnique hp hX htrack ht hmg hmh he he' hcta
  alloc_wr_rd := by
    intro h i pc a bs g j pc' a' bs' l hmh hmg he he' _ ⟨hsz, hloc⟩ hcta hcov
    have hg := Frame.lt_of_get hX he'
    obtain ⟨k, hkj, pck, ha, -⟩ := TraceMma.alloc_before_read hp hX htrack hg hmg he'
    obtain ⟨⟨y, jy⟩, bsy, ⟨pcy, hey⟩, hbefore⟩ :=
      store_before (tmemFacts ht) hX hg hkj ha he'
    have hw : X.MemWrites (.thread (y, jy)) _ bsy := .inl ⟨pcy, hey⟩
    obtain ⟨y', j', -, -, href, hmy, hyc, -⟩ :=
      alloc_write_origin hp hX ht hm hw.intent
        (l := Protocol.wordLoc L (cta L g)) ⟨rfl, rfl, le_rfl, by simp [Protocol.wordLoc]⟩
        ⟨rfl, le_rfl, by simp [Protocol.wordLoc]⟩
    have hpairs : (y, jy) = (y', j') := by injection href
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairs
    have hw' := allocWriteUnique hp hX htrack ht hmh hmy he hey (hcta.trans hyc.symm)
    rw [hw']
    exact hbefore l hcov (by simpa only [Acc.Covers, Protocol.wordLoc, hloc, hsz] using hcov)
  stat_wr_rd := Protocol.stat_wr_rd hp hX ht hspin (Protocol.statRounds ht)

/-- The remaining memory-order premises for assembly. -/
structure OrderPremises (p : Params) (L : Launch) (X : Execution) : Prop where
  load : LoadOrdersRest L X
  staging : CopyUses L X
  output_reads : ∀ {r : AsyncCopy.Ref} {a : Acc} {l : Loc}, X.Intent r a false →
    a.Covers l → (p.oRegion.Contains l ∨ p.lseRegion.Contains l) → False

/-- Assemble safety, progress, the execution bound and the output result from the thread
contract and the protocol facts of each consistent execution. -/
theorem correct_of_contract (hp : Pre p L m) {T : TileMap} (hc : Contract p L m T)
    (htrack : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hfinal : ∀ X, Consistent L kernel Assumptions.all m X → CorrFinalCredit L X)
    (horders : ∀ X, Consistent L kernel Assumptions.all m X → OrderPremises p L X)
    (ha : ∀ X, Consistent L kernel Assumptions.all m X → OperandSources L X)
    (hv : ∀ X, Consistent L kernel Assumptions.all m X → ValueOpen p L X T) :
    Correct kernel Assumptions.all L m (Post p m) := by
  obtain ⟨n, hb⟩ := hc.bound
  have htc (X : Execution) (hX : Consistent L kernel Assumptions.all m X) : TcExtra L X :=
    tcExtra hp hX (hc.facts X hX) (hc.async X hX).spin
      (corrMmaCover hp hX (hc.facts X hX) (hc.async X hX).spin (hfinal X hX))
  have ht : ∀ X, Consistent L kernel Assumptions.all m X → TmemProto L X :=
    fun X hX => tmemProtocol hp hX hc (htrack X hX)
  have ho (X : Execution) (hX : Consistent L kernel Assumptions.all m X) : Orders p L X := by
    have hf := hc.facts X hX
    have hspin := (hc.async X hX).spin
    have hm := memFacts hf (hc.mem X hX)
    have hst := stagingOrders hp hX hf (horders X hX).staging
    obtain ⟨hT, hV⟩ := hc.tiles
    obtain ⟨D, hD⟩ := hV X hX
    exact ⟨loadOrders hp hX hf (loadExtra hf) hspin (horders X hX).load,
      hst, sharedOrders hp hX (htrack X hX) hf hm hspin,
      out_ordered hp hX hf (hc.locals X hX) hm hT hD hst (horders X hX).output_reads⟩
  have hs (X : Execution) (hX : Consistent L kernel Assumptions.all m X) : OpenFacts p L m X :=
    by
      have hf := hc.facts X hX
      have htr := htrack X hX
      have hspin := (hc.async X hX).spin
      have hcommits : TmemCommitsSeen L X := by
        intro g k pc sp rank l hg he hr hm hx
        rcases hm with ⟨st, hs⟩ | ⟨st, ho⟩
        · exact sCommitSeen hp hX htr hf hspin hg he hs hr hx
        · exact oCommitSeen hp hX htr hf hg he ho hr hx
      exact ⟨htc X hX, ho X hX, lifeObs_of hp hX hf (loadExtra hf) hspin
        (qLife hp hX htr) (qEmptyNext hp hX htr hf.ring) hcommits
          (mmasSeen hp hX htr hf (ht X hX))⟩
  have hm : ∀ X, Consistent L kernel Assumptions.all m X → ∀ i d s acc mask,
      X.MmaIssue i d s acc mask → TcMma.CompletedValues L Assumptions.all X i := by
    intro X hX
    obtain ⟨hT, hV⟩ := hc.tiles
    obtain ⟨D, hD⟩ := hV X hX
    have hthread := hc.facts X hX
    have hasync := hc.async X hX
    obtain ⟨I, hI, -⟩ := operandVals hp hX hasync hT hD.ld hD.tile hthread (hv X hX).operand
    exact completedValues hp hX (tcThread hX hthread (htc X hX))
      (tcHandoffs hp hX hthread hasync.spin)
      (accessLive hp hX hthread (tmemFacts hthread) (ht X hX)) hI hthread hD.soft
      (corr_f32 hD)
  have hr := result_of_open hp hc ht htc (fun X hX => (ho X hX).staging) hv
  exact correct_of (safe_of_open hp hc ht hs hm) (progress_of_contract hp hc ha)
    (terminates_of_count n hb hc.copies) hr

end PTX.Kernels.TmlFa4Fwd.Proof.Assembly
