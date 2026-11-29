-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.Export
public import Kernels.TmlFa4Fwd.Proof.Protocol.Life.Def
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Aligned
public import Kernels.TmlFa4Fwd.Proof.Softmax.Export.NoUb
public import Kernels.TmlFa4Fwd.Proof.Top.NoTma
public import Lemmas.Flow.PollSynced
import Kernels.TmlFa4Fwd.Proof.Common.Frame
import Kernels.TmlFa4Fwd.Proof.Correction.Export.NoUb
import Kernels.TmlFa4Fwd.Proof.Correction.Export.Poll
import Kernels.TmlFa4Fwd.Proof.Correction.Export.TcAgree
import Kernels.TmlFa4Fwd.Proof.Epilogue.Export.Poll
import Kernels.TmlFa4Fwd.Proof.Lib.Guarded
import Kernels.TmlFa4Fwd.Proof.Loader.Export.Poll
import Kernels.TmlFa4Fwd.Proof.Mma.Export.Poll
import Kernels.TmlFa4Fwd.Proof.Protocol.Bar.Aligned
import Kernels.TmlFa4Fwd.Proof.Protocol.Bias.Ordered
import Kernels.TmlFa4Fwd.Proof.Protocol.Bias.Read
import Kernels.TmlFa4Fwd.Proof.Protocol.Credit.NoCtaBar
import Kernels.TmlFa4Fwd.Proof.Protocol.Life.Bias
import Kernels.TmlFa4Fwd.Proof.Protocol.Life.Channels
import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar.FaultFree
import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar.SiteUse
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.Alloc
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.CopySource
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.Global
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.Lifetime
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.MemOrdered
import Kernels.TmlFa4Fwd.Proof.Protocol.Shared.OutOrdered
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Facts
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.FactsProof
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Handoffs
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Issue
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Reads
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Sources
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Writes
import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Elements
import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Results
import Kernels.TmlFa4Fwd.Proof.Protocol.Values.StatReadsAll
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.Lands
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.Poll
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.TcPlace
import Kernels.TmlFa4Fwd.Proof.Top.Base
import Kernels.TmlFa4Fwd.Proof.Top.Prog.Entry
import Kernels.TmlFa4Fwd.Proof.Top.Table
import Lemmas.Flow.NotClc

public section

/-! # Safety classes for `TmlFa4Fwd` (consolidated from `Top/Safe/*`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Top
open PTX PTX.Proof PTX.Flow

variable {p : Params} {l : Launch} {m : Mem0}

-- === NoCtaBar ===
/-- **ERR-CTA-BARRIER.** -/
theorem Safe.noCtaBar (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) : ¬ CtaBarFault l X :=
  Proof.noCtaBar hp hX (launchFollow hp hX)

-- === NoMixed ===
/-- **ERR-MIXED-SIZE**: shared and local memory are ordered, and the global writes are LSE words and
single O bytes, which nothing reads (`no_mixed`). -/
theorem Safe.noMixed (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) : ¬ Mixed l X :=
  no_mixed hp hX (launchFollow hp hX)

-- === NoRace ===
/-- **ERR-DATA-RACE**: shared and local memory are ordered, and two output writes of a byte are
ordered or write one value (`out_ordered`). -/
theorem Safe.noRace (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) : ¬ Race l X :=
  no_race hp hX (launchFollow hp hX) (out_ordered hp hX (launchFollow hp hX))

-- === NoSharedLifetime ===
/-- **ERR-SHARED-LIFETIME**. -/
theorem Safe.noSharedLifetime (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ SharedLifetimeUnsafe l kernel Assumptions.all X :=
  Life.no_sharedLifetime hp hX (launchFollow hp hX)
    (Life.bias_loads_finished hp hX (launchFollow hp hX))

-- === NoUnalloc ===
/-- **ERR-UNALLOCATED-ACCESS**: every access lies in a launched CTA's
shared window, its lane's local memory, or a tensor of the launch (`no_unalloc`, `cpSrc`). -/
theorem Safe.noUnalloc (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ Unalloc m X :=
  no_unalloc hp hX (launchFollow hp hX) (cpSrc hp hX (launchFollow hp hX))

-- === NoTmemReads ===
/-- **ERR-TMEM-RACE** (an MMA read and a write), by the orders of the Tensor Memory accesses
from the hand-offs of the S, P and O channels (`Tm.handoffs`). -/
theorem Safe.noTmemReads (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ TcMma.ReadsUnsafe l X :=
  have hF := launchFollow hp hX
  Tm.reads_safe hp (Tm.scoreFacts hp hX hF) (Tm.oAccFacts hp hX hF) (Tm.handoffs hp hX hF)

-- === NoTmemWrites ===
/-- **ERR-TMEM-RACE** (two writes of a cell), by the orders of the Tensor Memory accesses
from the hand-offs of the S, P and O channels (`Tm.handoffs`). -/
theorem Safe.noTmemWrites (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ TcMma.WritesUnsafe l X :=
  have hF := launchFollow hp hX
  Tm.writes_safe hp (Tm.scoreFacts hp hX hF) (Tm.oAccFacts hp hX hF) (Tm.handoffs hp hX hF)

-- === NoTmemInstruction ===
/-- **Each unmasked result of a completed MMA has a value.** -/
theorem Safe.mmaValues (hp : Pre p l m)
    {X : Execution} (hX : Consistent l kernel Assumptions.all m X) (i : EvId) (d : Nat)
    (s : TcMma.OperandSpec) (acc : Bool) (mask : List Nat) (hi : X.MmaIssue i d s acc mask) :
    TcMma.CompletedValues l Assumptions.all X i :=
  have hF := launchFollow hp hX
  Values.completedValues hp hX hF (guardedOfNoObjectFault hX (no_fault hp hX hF))
    (Values.elementFacts hp hX hF (Values.softFacts hp hX hF)) hi

/-- **ERR-TC-MMA**. -/
theorem Safe.noTmemInstruction (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ TcMma.InstructionUnsafe l Assumptions.all X :=
  Tm.instruction_safe hp hX (launchFollow hp hX) (Safe.mmaValues hp hX)

-- === NoTmemSource ===
/-- **ERR-TMEM-READ-SOURCE** from the open part of ERR-TC-MMA: the read sources are proved
(`Tm.source_safe`). -/
theorem Safe.noTmemSource (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ TcMma.SourceUnsafe l Assumptions.all X :=
  fun h => h (Tm.source_safe hp hX (launchFollow hp hX) (Safe.mmaValues hp hX))

-- === SmScores ===
/-- **A softmax lane makes no undefined behaviour** when its score loads return numbers. -/
theorem softNoUb (hp : Pre p l m) (hX : Consistent l kernel Assumptions.all m X)
    (hFw : Follow p l X) (hScore : SmWarp.ScorePayloads p l X) {g k : Nat} {e : Event}
    (hw : Prologue.warpIndex l g < 8) (he : X.get (g, k) = some e) (f : Fault) : e.kind ≠ .ub f :=
  SmWarp.noUb_of_scores hp hX (biasReadHandoff hp hX hFw
    (inputsUnwritten hp (noInputWrite hp hX hFw)) (biasWrites hp hX hFw)) hScore hw he f

-- === NoUb ===
/-- **A softmax or correction lane makes no undefined behaviour.** -/
theorem Safe.dataNoUb (hp : Pre p l m)
    {X : Execution} (hX : Consistent l kernel Assumptions.all m X) {g k : Nat} {e : Event}
    (hw : Prologue.warpIndex l g < 12) (he : X.get (g, k) = some e) (f : Fault) :
    e.kind ≠ .ub f := by
  have hFw := launchFollow hp hX
  have hE := Values.softFacts hp hX hFw
  by_cases h8 : Prologue.warpIndex l g < 8
  · exact softNoUb hp hX hFw (Values.scorePayloads hp hX hFw hE) h8 he f
  · exact CorrWarp.noUb_of_data hp hX ⟨by omega, by omega⟩ (Frame.lt_of_get hX he) rfl
      (Values.dataTo hp hX hFw hE (Frame.lt_of_get hX he) (by omega) (by omega)) he f

-- === TmaRest ===
/-- **ERR-OBJECT-LIFETIME (the parts other than initialization and publication)**: no record of an
object faults (`no_fault`), no access meets an object's bytes, no two copies of a `cp.async` group
overlap and no copy is masked. -/
theorem Safe.tmaRest (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    TmaRest l m X where
  fault := fun o r hr _ => no_fault hp hX (launchFollow hp hX) o r hr
  acc := acc_free hp hX (launchFollow hp hX)
  overlap := no_overlap hp hX (launchFollow hp hX)
  masked := no_masked hp hX (launchFollow hp hX)

-- === NoWarpDivergence ===
/-- **Two lanes of a warp polling at one position are ordered** unless they poll one barrier. -/
theorem poll_synced (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) (hFw : Follow p l X) :
    PollSynced l kernel Assumptions.all X := by
  intro g h k k' pc mo mo' pr pr' ok ok' acq acq' sc sc' _ _ _ hs he he' hb hd
  have hne : mo ≠ mo' := by
    rcases hd with hd | hd
    · exact hd
    · rw [pollBranch_sel hb] at hd; cases hd
  have hw16 := Prologue.warpIndex_lt hp g
  by_cases h8 : Prologue.warpIndex l g < 8
  · exact absurd (soft_poll_same hp hX hFw h8 hs he he') hne
  by_cases h12 : Prologue.warpIndex l g ≤ 11
  · exact absurd (corr_poll_same hp hX hFw (by omega) h12 hs he he') hne
  by_cases h : Prologue.warpIndex l g = 12
  · exact (mma_poll_same hp hX hFw h hs he he').resolve_left hne
  by_cases h : Prologue.warpIndex l g = 13
  · exact absurd (out_poll_same hp hX hFw h hs he he') hne
  · exact (ld_poll_same hp hX hFw (by omega) hs he he').resolve_left hne

/-- **ERR-NONUNIFORM-GUARD.** -/
theorem Safe.noWarpDivergence (hp : Pre p l m) {X : Execution}
    (hX : Consistent l kernel Assumptions.all m X) :
    ¬ WarpDivergent l kernel Assumptions.all X :=
  not_warpDivergent_synced pollGuards localLands (poll_synced hp hX (launchFollow hp hX))

-- === NoAligned ===
private theorem req_kind {pc : Nat} {k : Kind} (h : SetMaxNReg.isRequest ⟨pc, k⟩ = true) :
    ∃ inc n inst, k = .setMaxReg inc n inst := by
  cases k <;> simp_all [SetMaxNReg.isRequest]

/-- **ERR-ALIGNED-MISMATCH.** -/
theorem Safe.noAligned (hp : Pre p l m)
    {X : Execution} (hX : Consistent l kernel Assumptions.all m X) (hub : ¬ HasUb X) :
    ¬ AlignedMismatch l kernel X := by
  rintro ⟨c, hc⟩
  have hFw := launchFollow hp hX
  cases c with
  | tc =>
    rcases hc with hc | hc
    · obtain ⟨e, f, k, pc, pc', ke, kf, hw, hke, hkf, he, hf, hne⟩ :=
        (AlignedClass.divergent_tc_iff l).mp hc
      obtain ⟨h1, h2⟩ : pc = pc' ∧ tcStatic ke = tcStatic kf := by
        rcases Nat.lt_or_ge (Prologue.warpIndex l e.1) 12 with h12 | h12
        · rcases Nat.lt_or_ge (Prologue.warpIndex l e.1) 8 with h8 | h8
          · exact soft_tc_uniform hp hX hFw hw h8 hke hkf he hf
          · exact corr_tc_uniform hp hX hFw hub hw h8 (by omega) hke hkf he hf
        · exact tc_uniform hp hX hFw hw h12 hke hkf he hf
      exact hne.elim (fun h => h h1) (fun h => h h2)
    · obtain ⟨e, f, k, hw, hke, hx⟩ := (AlignedClass.exited_tc_iff l).mp hc
      rcases Nat.lt_or_ge (Prologue.warpIndex l e.1) 12 with h12 | h12
      · rcases Nat.lt_or_ge (Prologue.warpIndex l e.1) 8 with h8 | h8
        · exact soft_tc_unexited hp hX hFw hw h8 hke hx
        · exact corr_tc_unexited hp hX hFw hub hw h8 (by omega) hke hx
      · exact tc_unexited hp hX hFw hw h12 hke hx
  | bar => exact hc.elim (bar_not_divergent hp hX hFw) (bar_not_exited hp hX hFw)
  | cluster =>
    have hno : ∀ e ev, X.get e = some ev → isCluster ev = false := by
      intro e ⟨pc, k⟩ he
      cases k <;> try rfl
      rename_i op
      exact (Flow.no_kind_of_code hX Flow.clusterOp (fun k => ∃ op, k = .cluster op)
        (fun _ ⟨_, h⟩ => by cases h)
        (fun hf ⟨_, hk⟩ => by rw [Flow.fires_cluster_op hf hk]; rfl) kernel_noCluster he
        ⟨op, rfl⟩).elim
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, hno _ _ he] at hme; cases hme
    · have hme' : isCluster ev = true := hme
      rw [hno _ _ he] at hme'; cases hme'
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, noMatrixEvent hX he] at hme; cases hme
    · have hme' : isMatrix ev = true := hme
      rw [noMatrixEvent hX he] at hme'; cases hme'
  | setMaxReg =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, hw, he, hf, hme, hmf, -, -, hne⟩ |
      ⟨e, f, ev, -, he, hme, -, ⟨pc, hx⟩, hle⟩
    · obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
      obtain ⟨inc', n', inst', rfl⟩ := req_kind hmf
      have h1 := req_pc (g := e.1) (k := e.2) hp hX he
      have h2 := req_pc (g := f.1) (k := f.2) hp hX hf
      have hwi : Prologue.warpIndex l e.1 = Prologue.warpIndex l f.1 := hw.2
      rcases hne with hne | hne
      · exact hne (by rw [h1, h2, hwi])
      · exact hne rfl
    · obtain ⟨pe, ke⟩ := ev
      obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
      have h0 := req_ord (g := e.1) (k := e.2) hp hX he
      have h1 := regExit hp hX (Frame.lt_of_get hX (g := f.1) (k := f.2) hx) hx
      have h2 : SetMaxNReg.ordinal X f ≤ (X.tr f.1).countP SetMaxNReg.isRequest :=
        (List.take_sublist _ _).countP_le
      have h3 : ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest = 0 := h0
      have h4 : (X.tr f.1).countP SetMaxNReg.isRequest ≤
          ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest := hle
      have h1' : 1 ≤ SetMaxNReg.ordinal X f := h1
      omega

end PTX.Kernels.TmlFa4Fwd.Proof.Top
