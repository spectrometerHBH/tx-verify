-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
import Kernels.InklingRelDecode.Proof.Dispatch.Export.Mbar
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Protocol.Bar.Groups
public import Lemmas.V5.Progress.Blocked
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.RegionByte
public import Lemmas.Protocol.SingleTmaRing.Faults
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Hw.Tensor.LoadBoxOnto
public import Lemmas.Hw.Tensor.LoadWritten
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Protocol.Values.KvByte
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Lemmas.Hw.Tcgen05.MmaBytePair
import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.BarRound
public import Lemmas.Hw.Tmem.AccessCp
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Lemmas.Hw.Step.CtaBarNamed
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Protocol.Values.Results
import Kernels.InklingRelDecode.Proof.Softmax.Export.BarPolls
import Lemmas.Hw.Tcgen05.ValuesByTcOrder
import Kernels.InklingRelDecode.Proof.Common.Export.BcastWord
import Kernels.InklingRelDecode.Proof.Common.Export.RegLedger
public import Kernels.InklingRelDecode.Proof.Common.Staged.DataNext
public import Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Common.WorkerNoUb
public import Kernels.InklingRelDecode.Proof.Epilogue.Strict.Lane
import Kernels.InklingRelDecode.Proof.Mma.Producer
import Kernels.InklingRelDecode.Proof.Softmax.EpilogueDeclarations
import Kernels.InklingRelDecode.Proof.Softmax.Export.AlphaDeclaration
import Kernels.InklingRelDecode.Proof.Softmax.Export.HalfValues
import Kernels.InklingRelDecode.Proof.Softmax.LateReciprocal
import Kernels.InklingRelDecode.Proof.Softmax.MbarFrames
import Kernels.InklingRelDecode.Proof.Softmax.ScaleDeclarations

/-! ## Top.Safe.UbWeaken -/

section

public section

/-! # Consumers derive the weaker forms from the global hypothesis -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

theorem NoUbOutside.of_noUb {L : Launch} {X : Execution} (h : ¬HasUb X) : NoUbOutside L X :=
  fun _ _ _ _ he => absurd ⟨_,_,_,he⟩ h

theorem NoUbBefore.of_noUb {X : Execution} (h : ¬HasUb X) (g k : Nat) : Frame5.NoUbBefore X g k :=
    by
  rintro j _ ⟨pc,kd⟩ he f rfl
  exact h ⟨_,_,_,he⟩

theorem NoUbLane.of_noUb {X : Execution} (h : ¬HasUb X) (g : Nat) : NoUbLane X g :=
  NoUbBefore.of_noUb h g _

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Top.Safe.Static -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Top.Safe
open PTX PTX.Proof

set_option maxRecDepth 100000

private def waitPcs : List Nat := [1257, 2239, 2374, 2462, 2510, 2565]

private theorem kernel_wait_pcs :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .wait) waitPcs = true := by
  decide +kernel

private def spinOk (pc : Nat) : Bool :=
  (kernel.spinExit? pc).isSome &&
    (match kernel.pollDst pc with
      | some p => kernel.spinPred p
      | none => false)

private theorem kernel_spins : waitPcs.all spinOk = true := by decide +kernel

private theorem canonical_of_spinOk {pc : Nat} (h : spinOk pc = true) :
    ∃ exit, kernel.CanonicalSpin pc exit := by
  unfold spinOk at h
  cases hs : kernel.spinExit? pc with
  | none => simp [hs] at h
  | some ex =>
    cases hp : kernel.pollDst pc with
    | none => simp [hs, hp] at h
    | some p =>
      simp only [hs, hp, Option.isSome_some, Bool.true_and] at h
      exact ⟨ex, hs, p, hp, h⟩

private theorem poll_spins {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {e : EvId} {pc : Nat} {m : Loc}
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get e = some ⟨pc, .wait m p ok acq sc⟩) : ∃ exit, kernel.CanonicalSpin pc exit := by
  rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  · have hmem := V5.Domain.OpPcsFast.mem kernel_wait_pcs hc (Export.OpClass.wait_of hf rfl)
    exact canonical_of_spinOk (List.all_eq_true.mp kernel_spins _ hmem)

public section

variable {Q : Params} {L : Launch} {m : Mem0}

theorem noClc {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ ClcUnsafe L X := by
  rintro ⟨_, _, _, _, _, _, ⟨pc, he⟩, _⟩
  exact Lib.no_clc hX he

theorem noCluster {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ ClusterFault L X :=
  Lib.noClusterFault hX

theorem noMatrix {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ MatrixUnsafe L Assumptions.all X :=
  Lib.noMatrixUnsafe hX

theorem noPollShape {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ PollShapeUnsafe kernel X := by
  rintro ⟨e, pc, loc, q, ok, acq, sc, he, hns, -⟩
  exact hns (poll_spins hX he)

theorem noTcCommit (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ¬ TcCommitUnsafe L X :=
  Lib.noTcCommitUnsafe hp hX

theorem noTensorStore {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ TensorStoreUnsafe Assumptions.all X := by
  rintro (⟨i, o, -, -, -, hio, -⟩ | ⟨i, s, -, -, ⟨pc, hi⟩, -⟩)
  · obtain ⟨⟨addr, pc, hi⟩, -⟩ := hX.store i o hio
    exact Lib.no_tensorStore hX hi
  · exact Lib.no_copy hX hi

end

end PTX.Kernels.InklingRelDecode.Proof.Top.Safe

end

/-! ## Top.Result.Frame -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

/-- **Every output-site store lies in the `OPart` or the `LsePart` array**, from the exact
location `store_address` gives. -/
theorem Result.output_placed {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    Protocol.Shared.OutputPlaced Q X := by
  intro ⟨g, k⟩ pc a bs he site l cov _
  have hsite : Protocol.Shared.IsStoreSite pc := by
    simp only [Protocol.Shared.outputSites, List.mem_cons, List.mem_map, List.mem_range] at site
    rcases site with rfl | ⟨j, hj, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨⟨j, hj⟩, rfl⟩
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨_, vt, sz, loc⟩ := Export.store_address hp hX hf he hsite
  have bx := (Lib.coordinate_bounds hp hg).1
  have tn := Lib.token_lt hp (Lib.coordinate_bounds hp hg).2.2 vt
  obtain ⟨_, _, hl3, hl4⟩ := cov
  rcases loc with ⟨j, _, hloc⟩ | ⟨_, _, hloc⟩ <;> rw [hloc] at hl3 hl4
  · have r := Lib.oLoc_range (Q := Q) _ _ ((L.ctaidOf (g/L.block)).get .y * 6 +
      Lib.rowM (g % L.block) % 6) (64 * (g % L.block / 16 % 2) + j.val) bx tn
      (by have := Lib.rowM_lt (g % L.block); have := (Lib.coordinate_bounds hp hg).2.1
          simp only [heads, kvHeads] at *; omega)
      (by have := j.isLt; simp only [headDim]; omega)
    simp only [oLoc, sz] at hl3 hl4 r
    exact .inl (by omega)
  · have r := Lib.lseLoc_range (Q := Q) _ _ ((L.ctaidOf (g/L.block)).get .y * 6 +
      Lib.rowM (g % L.block) % 6) bx tn
      (by have := Lib.rowM_lt (g % L.block); have := (Lib.coordinate_bounds hp hg).2.1
          simp only [heads, kvHeads] at *; omega)
    simp only [lseLoc, sz] at hl3 hl4 r
    exact .inr (by omega)

theorem Result.frame {Q L mem0 X m} (hp : Pre Q L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    (fin : IsFinal L mem0 X m) (placed : Protocol.Shared.OutputPlaced Q X) :
    ∀ l, l.space = .global →
    ¬ (Q.oBase ≤ l.addr ∧ l.addr < Q.oBase + oBytes Q) →
    ¬ (Q.lseBase ≤ l.addr ∧ l.addr < Q.lseBase + lseBytes Q) → m l = mem0 l := by
  intro l global outsideO outsideLse
  rcases fin with ⟨co, hco, written⟩
  apply (written l).2.1
  intro ref a bs write cover
  exact (Protocol.Shared.output_intent hp hX placed write.intent cover global).elim
    outsideO outsideLse

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Prog.LagReady -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing

private theorem due_blk {Q L X m g y p n} (hX : Consistent L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hg : g < L.threads) (hne : X.tr g ≠ []) (hy : y < L.threads)
    (hc : y / L.block = g / L.block) (due : Due Q L X g y p n) (short : (X.tr y).countP p < n) :
    Blk (scheduleV Q L) X g :=
  blk_of_lagsN hX hu hg hne hy (congrArg L.clusterOfCta hc) fun _ =>
    ⟨fun _ _ he => (short.not_ge (due.1 _ _ he)),Nat.lt_of_not_ge fun h => short.not_ge (due.2 h)⟩

private theorem sum_arr (δ n : Nat) : ∑ b, dueArr δ n b = n := by
  simp [Fin.sum_univ_two,dueArr]
  omega

private theorem sum_cp (δ n : Nat) : ∑ b, dueCp δ n b = 8*n := by
  simp [Fin.sum_univ_three,dueCp]
  omega

private theorem warps (b : Fin 3) : (if b = 2 then 6 else b.val) < 8 := by
  split <;> omega

private theorem copy_inj {Q L m X c} (hp : Pre Q L m) (hc : c < L.grid) :
    Function.Injective (copyLane L X c) := by
  intro a b hab
  have ha := (leader_warp (X := X) hp hc (warps a)).2.2
  have hb := (leader_warp (X := X) hp hc (warps b)).2.2
  change copyLane L X c a % L.block / 32 = _ at ha
  change copyLane L X c b % L.block / 32 = _ at hb
  rw [hab,hb] at ha
  exact (by decide : ∀ i j : Fin 3, (if j = 2 then 6 else j.val) =
    (if i = 2 then 6 else i.val) → i = j) a b ha

private theorem arr_props {Q L m c} (hp : Pre Q L m) (hc : c < L.grid) (b : Fin 2) :
    arrivalLane L c b < L.threads ∧ arrivalLane L c b / L.block = c := by
  simp only [arrivalLane,Launch.threads,hp.block]
  split <;> omega

theorem ready_blk {Q L m X g l q sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : ¬ HasUb X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hi : Mbar.InitRows L X) (_won : WonCommit L X)
    (words : RoleBytes L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2462,.wait l q false true sc⟩) :
    WaitBlk (scheduleV Q L) X g l q := by
  classical
  have hf := followed X hX
  obtain ⟨s,rfl,hq⟩ := next_slot (r := .ready) rows hn
  let c := g / L.block
  let l := Ring.ready.obj L c s
  let n := V5.okPolls l (X.tr g) + 1
  let δ := preload Q L c s
  have hg := hn.lt
  have hc : c < L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have hw : Waiting L m X .ready c s g := ⟨rfl,q,sc,hn⟩
  have ring := ready_slot hp hX hf (rows X hX) hi hc s
  obtain ⟨st,hst⟩ := Unit.final_of_init hX ring.full_init ring.full_noInval
    (wait_published hp hX hw)
  refine ⟨st,hst,fun hpar => ?_⟩
  have hle := ready_phase hX ring slot_fits (g := g)
    (fun he hm => hm ▸ commit_before_wait hp hX followed rows hw he hm) hst
  change st.phase ≤ V5.okPolls l (X.tr g) + 1 at hle
  change q%2 = (V5.okPolls l (X.tr g) + 0)%2 at hq
  have hpast : st.phase < n := by dsimp [n]; omega
  have ne := (poll_floor hp hf (by decide) hn).1
  have short := ready_short hX ring slot_fits hst
  rcases short with ha | hpkt
  · have inj : Function.Injective (arrivalLane L c) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [arrivalLane] at *
    have hsum := arrivals_recorded hX ring slot_fits _ inj
    change ∑ b, (X.tr (arrivalLane L c b)).countP (V5.arrivesOn l) ≤ _ at hsum
    by_contra! hblk
    have allDue (b : Fin 2) :
        dueArr δ n b ≤ (X.tr (arrivalLane L c b)).countP (V5.arrivesOn l) := by
      by_contra! h
      obtain ⟨hy,hc'⟩ := arr_props hp hc b
      apply hblk (due_blk hX hu hg ne hy hc' _ h)
      fin_cases b
      · exact preload_arrive_due hp hX hf hw
      · exact loader_arrive_due hp hX hf rows words (.of_noUb hu) hw
    have bound := (Finset.sum_le_sum fun b _ => allDue b).trans hsum
    rw [sum_arr] at bound
    omega
  · by_cases ht : Descent.Obl L X .tensor
    · exact .inl ⟨.tensor,.inr (.inr (.inl rfl)),ht⟩
    have hsum := copies_recorded hX ring slot_fits (copyLane L X c) (copy_inj hp hc) ht
    change ∑ b, (X.tr (copyLane L X c b)).countP (issuesTo l) ≤ _ at hsum
    change _ < 8 * (st.phase+1) at hpkt
    by_contra! hblk
    have allDue (b : Fin 3) : dueCp δ n b ≤ (X.tr (copyLane L X c b)).countP (issuesTo l) := by
      by_contra! h
      obtain ⟨hy,hc',_⟩ := leader_warp (X := X) hp hc (warps b)
      apply hblk
      apply due_blk hX hu hg ne hy hc' _ h
      by_cases worker : b=2
      · subst b
        exact loader_copy_due hp hX hf rows words (.of_noUb hu) hw
      · exact preload_copy_due hp hX hf hw b worker
    have bound := (Finset.sum_le_sum fun b _ => allDue b).trans hsum
    rw [sum_cp] at bound
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Top.Inputs -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

/-- Assemble the role rows for each consistent execution, including the witness
execution of a next poll. Role placement follows from the same trace. -/
theorem mbarRows_of {Q L m} (hp : Pre Q L m)
    {X} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) : MbarRows Q L X :=
  ⟨Startup.Export.mbarRow (Q := Q) hX, Prologue.Export.mbarRow hp hX hf,
   Softmax.Export.mbarRow hp hX hf,
   Epilogue.Export.mbarRow hp hX hf, Dispatch.Export.mbarRow hp hX hf,
   Loader.Export.mbarRow hp hX hf,
   Mma.Export.mbarRow hp hX hf, Export.mbar_place hp hX hf⟩

theorem initRows_of {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) : Mbar.InitRows L X := by
  have rows := mbarRows_of hp hX hf
  constructor
  rintro ⟨g,k⟩ e l he hm nu
  by_cases late : 574≤e.pc
  · exact Mbar.post_publication hp hX rows he hm late
  · exact Mbar.preload_published hp hX rows he hm (by omega) nu

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Prog.Blockers -/

section

public section

/-! # Consolidated Inkling `Top/Prog/Blockers` -/

-- === ScalarLag ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.V5.Progress MbarRow

noncomputable def Object.producer (o : Object) (L : Launch) (X : Execution) (c : Nat) :=
  match o with | .prob _ => c*L.block | _ => KV.leader L X c 7

def Object.issue (o : Object) (l : Loc) :=
  match o with | .prob _ => V5.arrivesOn l | _ => V5.Domain.commitsTo l

private def label (o : Object) (es : List Event) :=
  match o with
  | .prob _ => es.countP (fun e : Event => e.pc==1013)
  | .score _ => V5.pollRound 2462 es-1
  | .done => V5.pollRound 2510 es-1

/-- The block ordinal of an actual arrival or commit witnesses one distinct issue. -/
private theorem due {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : ¬HasUb X) (hc : c<L.grid)
    (o : Object) (r : Nat) (hi : r<Lib.blocksOf Q L c) (slot : o=o.atRound r)
    (late : let y := o.producer L X c
      (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨ o.waitSlot r≤threadTime (scheduleV Q L) X y) :
    ∃ k e, X.get (o.producer L X c,k)=some e ∧ o.issue (o.loc L c) e ∧
      label o ((X.tr (o.producer L X c)).take k)=r := by
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have wins := Warp.leader_wins hp hX hc (by decide : 7<8)
  cases o with
  | prob s =>
    have hg : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
    have cta : c*L.block/L.block=c := by simp [hp.block]
    have lead : c*L.block%L.block=0 := by simp
    obtain ⟨k,get,tag⟩ : Softmax.Export.Published L X (c*L.block) r := by
      by_contra miss
      obtain ⟨early,live⟩ := Softmax.Export.prob_short hp hX hf (.of_noUb hu _) hg lead
        (by simpa only [cta] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.probs r)).not_ge clock
    have same : s=slot2 r := Object.prob.inj slot
    refine ⟨k,_,get,?_,tag⟩
    simp [Object.issue,V5.arrivesOn,sourceArrive,Object.loc,Object.offset,MbarRow.loc,cta,same]
  | score s =>
    obtain ⟨k,sp,get,bar,tag⟩ : Mma.Export.Issued X (KV.leader L X c 7) 2499 2462 r
        ((Object.score (slot2 r)).loc L ((KV.leader L X c 7)/L.block)) := by
      by_contra miss
      obtain ⟨early,live⟩ := Mma.Export.score_short hp hX hf words (.of_noUb hu) hy wy wins
        (by simpa only [cy] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.scores r)).not_ge clock
    refine ⟨k,_,get,?_,by simp only [label,Object.producer,tag,Nat.add_sub_cancel]⟩
    have same : s=slot2 r := Object.score.inj slot
    simp [Object.issue,V5.Domain.commitsTo,bar,cy,same]
  | done =>
    obtain ⟨k,sp,get,bar,tag⟩ : Mma.Export.Issued X (KV.leader L X c 7) 2548 2510 r
        (Object.done.loc L ((KV.leader L X c 7)/L.block)) := by
      by_contra miss
      obtain ⟨early,live⟩ := Mma.Export.done_short hp hX hf words (.of_noUb hu) hy wy wins
        (by simpa only [cy] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.done (r+1))).not_ge clock
    refine ⟨k,_,get,?_,by simp only [label,Object.producer,tag,Nat.add_sub_cancel]⟩
    simp [Object.issue,V5.Domain.commitsTo,bar,cy]

/-- All three scalar channels have a schedule bound from their trace rows. An unissued
block forces a live producer even if its trace ends before its election or its first issue. -/
theorem lag {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : ¬HasUb X) (hc : c<L.grid)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y) (o : Object) :
    ∃ τ, LagN (scheduleV Q L) X (o.loc L c) 0 (·=o.producer L X c) (Waiting L m X o c) τ
      (o.visits (Lib.blocksOf Q L c)) (o.issue (o.loc L c)) := by
  apply Lib.producer_lag _ _ _ _ _ _ (fun j => o.waitSlot (o.blockOf j))
    (mono := o.wait_mono.comp o.block_mono)
  · intro g hn
    obtain ⟨bound,clock⟩ := wait_clock hp hf rows hn
    exact ⟨bound,clock.le⟩
  · intro j bound late
    apply Lib.count_of_occurrences (fun k _ => label o ((X.tr (o.producer L X c)).take k)/o.width)
    intro i
    have ij : i.val≤j := by have := i.isLt; omega
    obtain ⟨k,e,he,prod,tag⟩ := due hp hX hf words hu hc o (o.blockOf i)
      (Object.last_block.mp (ij.trans_lt bound)) (o.at_block _) (late.imp_right
        ((o.wait_mono (o.block_mono ij)).trans ·))
    refine ⟨k,e,he,prod,?_⟩
    rw [tag]
    cases o <;> simp only [Object.blockOf,Object.width,Object.index] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
end

-- === ScalarBlocker ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.V5.Progress PTX.MbarRing MbarRow

private theorem init_slot (o : Object) :
    ∃ j : Fin 12, initOffset j=o.offset := by
  cases o with
  | score s => fin_cases s <;> first | exact ⟨6,rfl⟩ | exact ⟨8,rfl⟩
  | prob s => fin_cases s <;> first | exact ⟨7,rfl⟩ | exact ⟨9,rfl⟩
  | done => exact ⟨10,rfl⟩

/-- Once per-slot credit is known, a failed score or done poll is blocked by
the issuing lane or by an undelivered commit. No causal path premise is needed. -/
theorem notify_blocker {Q L m X c g q sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (rows : ∀ Y, Consistent L kernel Assumptions.all m Y →
      MbarRows Q L Y) (init : Mbar.InitRows L X) (words : RoleBytes L X) (o : Object)
    (cm : (∃ s,o=.score s) ∨ o=.done) (credit : Credit L m X o)
    (free : ∀ r ∈ X.objects (o.loc L c), r.fault=none)
    (hn : NextEv L kernel Assumptions.all m X g ⟨o.pc,.wait (o.loc L c) q false true sc⟩) :
    WaitBlk (scheduleV Q L) X g (o.loc L c) q := by
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := id hn
  have cta := (wait_obj (rows Y hY) hg get).1
  have hc : c<L.grid := cta ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have after : Export.afterInit o.pc := by
    rcases cm with ⟨s,rfl⟩|rfl <;> simp only [Object.pc] <;> decide
  obtain ⟨idx,off⟩ := init_slot o
  have live := Mbar.next_published hp hX hn after idx
  simp only [MbarRow.loc,cta,off] at live
  have obj := notification hp hX hf (rows X hX) init (c := c) cm
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  refine ⟨st,state,fun blocked => ?_⟩
  let y := KV.leader L X c 7
  let l := o.loc L c
  have wait : Waiting L m X o c g := ⟨q,sc,hn⟩
  have cap := credit c g wait
  have par := parity (rows Y hY) hg get
  rw [pre] at par
  have phases := obj.phase_le_commit_count hX state
  change st.phase≤(X.tr y).countP (V5.Domain.commitsTo l) at phases
  change st.phase%2=q%2 at blocked
  change q=V5.okPolls l (X.tr g)%2 at par
  change (X.tr y).countP (V5.Domain.commitsTo l)≤V5.okPolls l (X.tr g)+1 at cap
  have le : st.phase≤V5.okPolls l (X.tr g) := by omega
  classical
  by_cases all : ∀ i s rank loc, X.Commit i s → TcCommit.target s rank=some loc →
      rank ∈ X.tcNotified i
  · have lower := Notify.Obj.phase_ge_of_records hX obj state le_rfl (fun _ ht =>
      Notify.Obj.notified_rec hX free (fun he a => ⟨0,OFinal.target_zero hp hX hf he a⟩) all ht)
    obtain ⟨τ,clock⟩ := lag hp hX hf words hu hc rows o
    obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
    have who : y=o.producer L X c := by rcases cm with ⟨s,rfl⟩|rfl <;> rfl
    have early : 1199 < o.pc := by rcases cm with ⟨s,rfl⟩|rfl <;> simp only [Object.pc] <;> decide
    apply clock.blk hX hu hg wait (poll_floor hp hf (by omega) hn).1 who hy
      (congrArg L.clusterOfCta (cy.trans cta.symm))
    have equal : o.issue l=V5.Domain.commitsTo l := by rcases cm with ⟨s,rfl⟩|rfl <;> rfl
    rw [equal]
    exact (Nat.add_zero _).le.trans (lower.trans le)
  · exact .inl ⟨.commit,.inl rfl,all⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
end

-- === EmptyBlk ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing
open PTX.MBarrier hiding okPolls

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A nonzero phase requires a counted notification. Its reuse path implies a prior wait
even when the very first empty poll of a fresh slot has parity one. -/
private theorem first_empty {l y g δ} (hX : Consistent L kernel Assumptions.all m X)
    (o : Notify.Obj X l y l δ) {st : State} (hs : stateBefore (X.objects l)
      (X.objects l).length = some st) (hpos : 0 < st.phase)
    (reach : ∀ x ∈ Notify.S X l y l,
      Relation.TransGen (DepStep L kernel X) (.thread (g,Poll.nth X l g 0),true)
        (Notify.it X l y l x.2,false)) : 0 < V5.okPolls l (X.tr g) := by
  have hc := o.units_eq_phase hX hs
  rw [o.units_eq_card] at hc
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hc.symm ▸ hpos)
  obtain ⟨_,hk'⟩ := Finset.mem_filter.mp hk
  cases hr : (X.objects l)[k]? with
  | none => rw [hr] at hk'; cases hk'
  | some r =>
    rw [hr,Option.any_some] at hk'
    obtain ⟨hf,_,_,ha⟩ := countedArrive_iff.mp hk'
    obtain ⟨x,hx,_⟩ := o.rec_S hr hf ha
    exact Poll.nth_present.mp (Unit.present_of_path (reach x hx))

theorem empty_blk (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hi : Mbar.InitRows L X) (_won : WonCommit L X)
    (words : RoleBytes L X) {g l q sc}
    (hn : NextEv L kernel Assumptions.all m X g ⟨2374,.wait l q false true sc⟩) :
    WaitBlk (scheduleV Q L) X g l q := by
  obtain ⟨s,rfl,hq⟩ := next_slot (r := .empty) rows hn
  let c := g / L.block
  let l := Ring.empty.obj L c s
  have hg := hn.lt
  have hc : c < L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have hw : Waiting L m X .empty c s g := ⟨rfl,q,sc,hn⟩
  have o := empty_obj hp hX hf (rows X hX) hi c s
  have ring := ready_slot hp hX hf (rows X hX) hi hc s
  obtain ⟨st,hst⟩ := Unit.final_of_init hX ring.empty_init ring.empty_noInval
    (wait_published hp hX hw)
  refine ⟨st,hst,fun hpar => ?_⟩
  have hδ := ring.δ_le
  change preload Q L c s ≤ 1 at hδ
  obtain ⟨Y,hY,_,next⟩ := id hn
  obtain ⟨_,_,_,warp,_,_⟩ := wait_info (r := .empty) (rows Y hY) hg next
  have path := empty_reuse hp hX hf (rows X hX) hc hg rfl warp ring slot_fits o
  change ∀ x ∈ Notify.S X l (leader L X c 7) l, ∀ j, j+preload Q L c s≤x.2 → _ at path
  have hy := leader_warp (X := X) hp hc (by decide : 7 < 8)
  have htgt : ∀ {k pc sp}, X.get (leader L X c 7,k) = some ⟨pc,.tc (.commit sp)⟩ →
      sp.mbar = l → ∃ rank, TcCommit.target sp rank = some l := by
    intro k pc sp he hl
    obtain ⟨off,rfl,_⟩ := Mma.Export.commit hp hX hf hy.2.2 he
    refine ⟨0,?_⟩
    rw [← hl]
    simp [TcCommit.target]
  change q%2 = (V5.okPolls l (X.tr g) + (1-preload Q L c s))%2 at hq
  have hpar' := hpar.trans hq
  by_cases hle : 1 - preload Q L c s ≤ V5.okPolls l (X.tr g)
  · have hreach : Notify.Reach L kernel Assumptions.all X l (leader L X c 7) l
        (1-preload Q L c s) g := by
      intro x hx j hj
      apply path x hx
      omega
    obtain ⟨hph,hshort | hmissing⟩ := o.blocker hX hreach
      (fun _ hr => SingleTmaRing.fault_free hX ring slot_fits (.inr rfl) hr) htgt hst hpar' hle
    · change st.phase ≤ V5.okPolls l (X.tr g) - (1-preload Q L c s) at hph
      change (X.tr _).countP (V5.Domain.commitsTo l) ≤ st.phase at hshort
      obtain ⟨_,_,lag⟩ := empty_lag hp hX hf words (.of_noUb hu) hc rows s
      exact lag.blk hX hu hg hw (poll_floor hp hf (by decide) hn).1 rfl hy.1
        (congrArg L.clusterOfCta hy.2.1) (by
          change (X.tr _).countP (V5.Domain.commitsTo l) + _ ≤ V5.okPolls l _; omega)
    · exact .inl ⟨.commit,.inl rfl,hmissing⟩
  · have hp0 : preload Q L c s = 0 := by omega
    have hpos : 0 < st.phase := by omega
    exact False.elim (by
      have := first_empty hX o hst hpos (g := g) fun x hx => path x hx 0 (by omega)
      change 0 < V5.okPolls l (X.tr g) at this
      omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
end

-- === OFinalBlk ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
open PTX PTX.V5.Progress PTX.MbarRing MbarRow

theorem wait_blk {Q L m X g l q sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : ¬HasUb X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q false true sc⟩) :
    WaitBlk (scheduleV Q L) X g l q := by
  obtain ⟨Y,hY,pref,get⟩ := hn
  obtain ⟨rfl,rfl,-,-⟩ := final_wait (rows Y hY) (V5.Frame.lt_of_get hY get) get
  have hn : NextEv L kernel Assumptions.all m X g _ := ⟨Y,hY,pref,get⟩
  let c := g/L.block
  have hg := hn.lt
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have hf := followed X hX
  have hz := wait_first hp hY (followed Y hY) (rows Y hY) get
  rw [pref] at hz
  change V5.okPolls (obj L c) (X.tr g)=0 at hz
  have o := history (c := c) hp hX hf (rows X hX) init
  have live := Mbar.next_published hp hX hn (by decide) (11 : Fin 12)
  obtain ⟨st,hst⟩ := Unit.final_of_init hX o.init o.noInval live
  refine ⟨st,hst,fun parity => ?_⟩
  have reach := final_reach (c := c) (h := g) hp hX hf (rows X hX) init
  obtain ⟨phase,short | missing⟩ := o.blocker hX reach (fault_free hp hX hf (rows X hX) init)
    (fun he addr => ⟨0,target_zero hp hX hf he addr⟩) hst (by rw [hz]; exact parity)
    (Nat.zero_le _)
  · obtain ⟨_,clock⟩ := lag hp hX followed rows (.of_noUb hu) hc
    have hy := KV.leader_warp (X := X) hp hc (by decide : 7<8)
    exact clock.blk hX hu hg ⟨sc,hn⟩ (poll_floor hp hf (by decide) hn).1 rfl hy.1
      (congrArg L.clusterOfCta hy.2.1) (by omega)
  · exact .inl ⟨.commit,.inl rfl,missing⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
end

-- === PObserve ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX PTX.V5.Progress PTX.MbarRing Scalar MbarRow

theorem wait_blk {Q L m X g l q sc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : ¬HasUb X) (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X) (words : RoleBytes L X) (free : ∀ r ∈ X.objects l, r.fault=none)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2510,.wait l q false true sc⟩) :
    WaitBlk (scheduleV Q L) X g l q := by
  have hg := hn.lt
  obtain ⟨Y,hY,pref,get⟩ := id hn
  let c := g/L.block
  let r := V5.pollRound 2510 (X.tr g)
  let s := slot2 r
  let o := Object.prob s
  have addr := wait_pc (rows Y hY) hg (.prob 0) get
  change l=(Object.prob (slot2 (V5.pollRound 2510 ((Y.tr g).take _)))).loc L c at addr
  rw [pref] at addr
  subst l
  have wait : Waiting L m X o c g := ⟨q,sc,hn⟩
  have par := parity (rows Y hY) hg get
  rw [pref] at par
  have n := count (rows Y hY) hg o (X.tr g).length
  simp only [roundAt,pref] at n
  change V5.okPolls (o.loc L c) (X.tr g)=o.visits r at n
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have obj := probability hX (rows X hX) init (c := c) s
  let idx : Fin 12 := ⟨7+2*s.val,by have := s.isLt; omega⟩
  have offset (u : Fin 2) : initOffset ⟨7+2*u.val,by have := u.isLt; omega⟩=Iface.pReady u := by
    fin_cases u <;> rfl
  have live := Mbar.next_published hp hX hn (by decide) idx
  rw [show initOffset idx=Iface.pReady s from offset s] at live
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  refine ⟨st,state,fun blocked => ?_⟩
  have upper := arrival_bound hp hX followed rows init words wait
  have one : o.visits (r+1)≤o.visits r+1 := by
    change (r+1+2-1-s.val)/2≤(r+2-1-s.val)/2+1
    omega
  have ceiling := Lib.unit_phase_le hX obj free state
  change V5.arrivals (o.loc L c) _≤o.visits (r+1) at upper
  change st.phase≤V5.arrivals (o.loc L c) (X.tr (c*L.block)) at ceiling
  change q=V5.okPolls (o.loc L c) (X.tr g)%2 at par
  change st.phase%2=q%2 at blocked
  have phase : st.phase≤V5.okPolls (o.loc L c) (X.tr g) := by omega
  obtain ⟨a,short⟩ := obj.blocked hX state
  have issued := Unit.arrivals_le_unitRec hX free (c*L.block)
  obtain ⟨_,clock⟩ := Scalar.lag hp hX (followed X hX) words hu hc rows o
  have hy : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  apply clock.blk hX hu hg wait (poll_floor hp (followed X hX) (by decide) hn).1
    (y := c*L.block) rfl hy (by rw [Nat.mul_div_cancel _ (hp.block ▸ by decide : 0<L.block)])
  exact (issued.trans short).trans phase

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P
end

-- === WaitStep ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Progress

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g pc q : Nat}
  {l : Loc} {sc : MbarScope}

private theorem wait_steps (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : 20 ≤ pc) (he : NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hb : WaitBlk (scheduleV Q L) X g l q) : Steps (scheduleV Q L) m X (.thread g) := by
  obtain ⟨hne, htime⟩ := poll_floor hp hF hpc he
  exact V5.Progress.mbar_at_steps Lib.assumptions_step hu hm hg hr hne
    (mbarAt_of (Lib.next_poll_blocked he hb)) (by omega) htime

public theorem loader_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (he : NextEv L kernel Assumptions.all m X g ⟨2374, .wait l q false true sc⟩)
    (hb : WaitBlk (scheduleV Q L) X g l q) : Steps (scheduleV Q L) m X (.thread g) :=
  wait_steps hp hm hu hF hg hr (by decide) he hb

public theorem mma_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : pc = 2462 ∨ pc = 2510)
    (he : NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hb : WaitBlk (scheduleV Q L) X g l q) : Steps (scheduleV Q L) m X (.thread g) :=
  wait_steps hp hm hu hF hg hr (by omega) he hb

public theorem softmax_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X) (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : pc=1257 ∨ pc=2239) (he : NextEv L kernel Assumptions.all m X g
      ⟨pc,.wait l q false true sc⟩) (hb : WaitBlk (scheduleV Q L) X g l q) :
    Steps (scheduleV Q L) m X (.thread g) :=
  wait_steps hp hm hu hf hg hr (by omega) he hb

public theorem epilogue_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X) (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (he : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q false true sc⟩)
    (hb : WaitBlk (scheduleV Q L) X g l q) : Steps (scheduleV Q L) m X (.thread g) :=
  wait_steps hp hm hu hf hg hr (by decide) he hb

public theorem prologue_wait_step (reg : 27≤pc ∧ pc<574)
    (he : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q false true sc⟩) :
    Steps (scheduleV Q L) m X (.thread g) :=
  (prologue_next he reg.1 reg.2 l q false true sc rfl).elim

end PTX.Kernels.InklingRelDecode.Proof.Export
end

-- === Classes ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

@[expose] def Prog.Poll (Q : Params) (L : Launch) (m : Mem0) (pc : Nat) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ {g}, V5.Frame.Pending L X g → Step.Released L X g →
    FailsAt L m X g pc → V5.Progress.Steps (scheduleV Q L) m X (.thread g)

@[expose] def Prog.Named (Q : Params) (L : Launch) (m : Mem0) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ {g}, V5.Frame.Pending L X g → ¬ Step.Released L X g →
    (V5.Progress.RegWait L X g ∨ V5.Progress.TmemWait L X g ∨ V5.Progress.BarWait L X g ∨
      V5.Progress.TcWait L X g) →
    V5.Progress.Steps (scheduleV Q L) m X (.thread g)

@[expose]
def Prog.Async (Q : Params) (L : Launch) (m : Mem0) (os : List Descent.Obligation) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ o ∈ os, Descent.Obl L X o → V5.Progress.Steps (scheduleV Q L) m X o

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === TcKv ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol Protocol.Values Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem sized_code :
    kernel.code.all
      (fun i => !V5.Domain.writeOp i.op || Export.V5Write.sizedWrite i.op) = true := by
  decide +kernel

/-- **A write covering a byte has a byte there.** -/
theorem Prog.wbyte_of_write (hX : Consistent L kernel Assumptions.all m X) {w a bs loc}
    (hw : X.MemWrites w a bs) (hc : a.Covers loc) : ∃ v, wbyte a bs loc = some v := by
  have hlen : bs.length = a.size → ∃ v, wbyte a bs loc = some v := fun h => by
    obtain ⟨-, -, h1, h2⟩ := hc
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  apply hlen
  rcases Lib.write_kinds hX hw with ⟨i, pc, rfl, he⟩ | ⟨i, x, y, z, addr, sp, rfl, -⟩
  · obtain ⟨_, bad⟩ | ⟨t, ins, o, -, hcode, hf⟩ := V5.Core.get_source hX he
    · cases bad
    have h := List.all_eq_true.mp sized_code ins (List.mem_of_getElem? hcode)
    rw [V5.Domain.fires_write_op hf rfl] at h
    exact Export.V5Write.fires_write_length hf rfl (by simpa using h)
  · obtain ⟨o, addr, b, -, -, -, -, sz, rfl, -⟩ := hw
    simp [sz]

/-- **The B operand byte of an issued MMA that lies in a ring slot has a copy of its use before
the read**, once the slot's ready barrier completed the use (`Values.read_ctx`). -/
theorem Prog.kvVisible {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) {g k pc dst s acc mask idx l}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩) (hl : s.byteLoc .b idx = some l) :
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
      ByteCausality L X l w (.async (g, k) (.mmaRead true idx)) := by
  obtain ⟨c, σ, hcg, hg, hbyte, hpoll⟩ := read_ctx hp hX hf rows words he
  obtain ⟨hc0, hs0⟩ := hbyte _ _ hl
  subst hg
  obtain ⟨gl, kl, pcl, a, sp, o, x, y, z, r, sl, kvh, isV, hh, dst', bar, hcp, ho, hos, hn, hwl,
    hu', -, hr, hsl, hkvh, hV, hH, hal, hspec⟩ := ring_copy_exists hp hX hf rows init words hu form
    hcg (TcMma.OperandSpec.byteLoc_shared hl) hc0 hs0 hpoll
  subst hspec
  have bnd := TensorCopy.writeLoc_bounds hwl
  simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes] at bnd
  have hi : X.TensorIssue (gl, kl) a o.spec := ⟨pcl, by rw [hos]; exact hcp⟩
  have hz : z < 2 := by have := bnd.2.2; omega
  have hb := copy_write_byte hp hX nub hr hsl hkvh hV hH ho hi hos hn (x := x) (y := y) (z := z)
    bnd.1 bnd.2.1 hz
  have memw : X.MemWrites (.async (gl, kl) (.write (.load x y z))) { loc := l, size := 1 }
      [_] := ⟨o, a, _, ho, hos ▸ ⟨pcl, hcp⟩, hos ▸ hwl, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rintent : X.Intent (.async (KV.leader L X c 7, k) (.mmaRead true idx))
      { loc := l, size := 1 } false :=
    ⟨rfl, rfl, .inl ⟨dst, s, acc, mask, ⟨pc, he⟩, by simpa using hl⟩⟩
  have cov : ({ loc := l, size := 1 } : Acc).Covers l := by simp [Acc.Covers, Loc.InRange]
  have ring : InRing L l := by
    refine ⟨TcMma.OperandSpec.byteLoc_shared hl, ?_⟩
    have := hs0
    unfold Iface.InSlot at this
    have h3 : 32768 * (σ.val + 1) ≤ 32768 * 3 := Nat.mul_le_mul_left _ σ.isLt
    generalize 32768 * (σ.val + 1) = P at *
    omega
  rcases copy_read_side hp hX hf rows init words memw.intent rintent cov cov ring
    (fun _ _ => nofun) ⟨_, _, _, rfl⟩ hc0 hs0 with ⟨-, bc⟩ | ⟨hlt, -⟩
  · exact ⟨_, _, _, memw, cov, bc⟩
  · exact absurd hu' (by
      have : Lib.readUseOf X (ringSlot Q L X c σ)
          (.async (KV.leader L X c 7, k) (.mmaRead true idx)) <
          Lib.copyUseOf X (ringSlot Q L X c σ) (.async (gl, kl) (.write (.load x y z))) := hlt
      intro h
      change _ = SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (KV.leader L X c 7, k) at h
      have h2 : SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (KV.leader L X c 7, k) < _ :=
        this
      omega)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

end
end

/-! ## Top.Safe.Base -/

section

public section

/-! # Consolidated Inkling `Top/Safe/Base` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top

section -- NoTma
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTma (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : ¬ TmaUnsafe L m X := by
  have fault : ∀ c < L.grid, ∀ j : Fin 12, 6≤j.val → j.val<11 →
      ∀ r ∈ X.objects ⟨.shared,c,L.sharedBase+MbarRow.initOffset j⟩, ¬ r.fault.isSome := by
    intro c hc j low high r hr
    obtain ⟨o,off⟩ := Protocol.Scalar.slot_object j low high
    have loc : (⟨.shared,c,L.sharedBase+MbarRow.initOffset j⟩ : Loc)=o.loc L c := by
      simp only [Protocol.Scalar.Object.loc,off]
    rw [loc] at hr
    have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
    simp [Protocol.Scalar.fault_free hp hX hf rows init words hc o r hr]
  rintro (⟨l,r,hr,bad⟩|⟨l,r,hr,bad⟩|⟨e,a,w,i,l,c,b,intent,ini,hit,over,bad,_⟩|bulk|mask)
  · obtain ⟨c,hc,j,rfl⟩ := Protocol.Mbar.record_loc hX rows init hr
    by_cases scalar : 6≤j.val
    · by_cases recurrent : j.val<11
      · exact fault c hc j scalar recurrent r hr bad
      · obtain rfl : j=11 := Fin.ext (by have := j.isLt; change j.val=11; omega)
        have free := Protocol.OFinal.fault_free hp hX hf rows init (c := c) r hr
        simp [free] at bad
    · let s : Fin 3 := ⟨j.val/2,by omega⟩
      have ring := Protocol.KV.ready_slot hp hX hf rows init hc s
      have fits := Protocol.KV.slot_fits (Q := Q) (X := X) (L := L) (c := c) (s := s)
      have layout : ∀ i : Fin 12, i.val<6 → ∀ u : Fin 3, i.val/2=u.val →
          MbarRow.initOffset i=Iface.kvReady u ∨ MbarRow.initOffset i=Iface.kvEmpty u := by decide
      have addr := layout j (by omega) s rfl
      have free := SingleTmaRing.fault_free hX ring fits (r := r)
        (addr.imp (congrArg (fun off => Loc.mk .shared c (L.sharedBase+off)))
          (congrArg (fun off => Loc.mk .shared c (L.sharedBase+off)))) hr
      simp [free] at bad
  · exact bad (Protocol.Mbar.published hX rows init hr)
  · obtain ⟨pc,get⟩ := ini
    obtain ⟨j,_,rfl,_⟩ := Protocol.Mbar.init_info rows (V5.Frame.lt_of_get hX get) get
    have ⟨space,_,lo,hi⟩ := over
    have bounds : ∀ j : Fin 12, 213216≤MbarRow.initOffset j ∧ MbarRow.initOffset j+8≤213336 :=
      by decide
    have off := bounds j
    dsimp [MbarRow.loc] at space lo hi
    exact Protocol.Shared.arena_clear hp hX hf intent hit space (by omega) (by omega)
  · exact not_cpAsyncOverlap_of_none (fun _ _ ⟨_,he⟩ _ => Lib.no_copy hX he) bulk
  · exact not_maskedRangeUnalloc_of_none (fun _ _ _ ⟨_,he⟩ _ => Lib.no_copy hX he) mask
end

section -- NoTmemInstruction
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- Every completed MMA's unmasked result cells have a derived value. -/
@[expose] def Safe.Completed (L : Launch) (X : Execution) : Prop :=
  ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.CompletedValues L Assumptions.all X i

/-- **ERR-TC-MMA**: MMA and copy instances are valid, given the values of the completed MMAs. -/
theorem Safe.noTmemInstruction (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hCV : Safe.Completed L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ TcMma.InstructionUnsafe L Assumptions.all X :=
  fun hU => hU ⟨fun i d s acc mask hi => by
    obtain ⟨g, k⟩ := i
    obtain ⟨pc, he⟩ := hi
    exact ⟨Mma.Export.issue_shape hp hX hf base he, hCV _ _ _ _ _ ⟨pc, he⟩⟩,
    fun i c hi => (Lib.no_cp hX i c hi).elim, Lib.collectorSafe_mma hX⟩
end

section -- NoTmemSource
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The mbarrier records do not fault**, so the Tensor Core order is acyclic. -/
theorem Safe.guarded (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : SyncGuarded L kernel X :=
  Lib.guardedOfNoObjectFault hX fun l r hr => by
    cases hf' : r.fault with
    | none => rfl
    | some f => exact absurd (.inl ⟨l, r, hr, by simp [hf']⟩) (Safe.noTma hp hX hf rows init)

/-- **ERR-TMEM-READ-SOURCE**: Tensor Memory reads have a source. -/
theorem Safe.noTmemSource (hp : Pre Q L m) {X : Execution}
    (base : Iface.BaseRead L X) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) (hCV : Safe.Completed L X) :
    ¬ TcMma.SourceUnsafe L Assumptions.all X := by
  unfold TcMma.SourceUnsafe
  rw [not_not, TcMma.sourceSafe_iff]
  have hG := Safe.guarded hp hX hf rows init
  have hws : TcMma.WritesSafe L X := not_not.mp
    (Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
      (Tmem.pv_store_order hp hX hf safe base rows init))
  have ht := Export.tmem_facts hp hX hf base
  have hcv : ∀ {r : EvId} {cell : TcMma.Cell}, ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      X.MmaCell i cell → TcMma.WriteBefore L X i r → TcMma.CompletedValues L Assumptions.all X i :=
    fun i d s acc mask hi _ _ => hCV i d s acc mask hi
  have hmd : Tmem.AccessCp.AsyncDoneDealloc L X := Tmem.async_done hp hX hf rows init base
  refine ⟨fun e j cell hl => by
      obtain ⟨s, v, h1, h2, -⟩ :=
        Tmem.ld_source_done hp hX hf (.of_noUb hu) safe base rows init hG hws ht hcv hl
      exact ⟨s, v, h1, h2⟩,
    fun i cell hd hc => ?_, fun i cell _ hc =>
    Tmem.a_source hp hX hf (.of_noUb hu) safe base rows init hG hws ht hmd hcv hc⟩
  by_cases hfirst : ∃ d s mask, X.get i = some ⟨Lib.pvIssue 0, .tc (.mma d s true mask)⟩
  · obtain ⟨g, kp⟩ := i
    obtain ⟨d, s, mask, e⟩ := hfirst
    exact Tmem.acc_source hp hX hf safe base rows init hG hws ht hmd hcv hd hc
      (Tmem.acc_first hp hX hf (.of_noUb hu) base hc e)
  · obtain ⟨g, kp⟩ := i
    exact Tmem.acc_source hp hX hf safe base rows init hG hws ht hmd hcv hd hc
      (Tmem.acc_prev hp hX hf (.of_noUb hu) base hc fun d s mask e => hfirst ⟨d, s, mask, e⟩)
end

section -- NoAssumptionUb
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noAssumptionUb (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (placed : Protocol.Shared.OutputPlaced Q X) :
    ¬ (∃ a ∈ Assumptions.all, a.ub L m X) := by
  have hin : ¬ Assumptions.inputReadOnly.ub L m X := by
    rintro ⟨P,ref,a,l,other,intent,cover,gl,_,hit⟩
    obtain ⟨o,lse,ob,lb⟩ := Lib.out_pinned hp other
    obtain ⟨na,nb⟩ := other.outputsApart _ hit
    rw [o,ob] at na
    rw [lse,lb] at nb
    exact (Protocol.Shared.output_intent hp hX placed intent cover gl).elim na nb
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (show False from hu)
    | exact hin hu
end

section -- NoRace
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The conflicts of a pair the class guard admits are ordered at every byte: every conflict is
ordered (`Protocol.Shared.role_ordered`, `mbar_ordered`, `query_ordered`, `kv_ordered`,
`base_ordered`, `scratch_ordered`, with `warp_stores_equal` for the stores of one warp, whose first
stage is `alpha_agree`) or an input read of global memory or two stores of one epilogue site. The
kernel has no atomic and no `.relaxed`/`.acquire`/`.release`/`.volatile` access outside the
mbarriers. -/
theorem Safe.ordered (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    {e f a b l} (con : Conflict X e f a b) (ca : a.Covers l) (cb : b.Covers l)
    (ne : ¬ SameValueWrites X e f a b) (guard : ¬ (a.SameFootprint b ∧ MorallyStrong L X e f a b)) :
    ByteCausality L X l e f ∨ ByteCausality L X l f e := by
  by_cases reg : Iface.InRole L l ∨ Iface.InMbar L l ∨ Iface.InQ L l ∨ Iface.InKv L l ∨
      Iface.InBase L l
  · rcases reg with word|mbar|query|kv|base
    · exact Protocol.Shared.role_ordered hp hX hf e f a b l con ca cb word ne
    · exact Protocol.Shared.mbar_ordered hp hX e f a b l con ca cb mbar ne
    · exact Protocol.Shared.query_ordered hp hX hf e f a b l con ca cb query ne
    · exact Protocol.Shared.kv_ordered hp hX hf rows init words
        hu e f a b l con ca cb kv ne
    · exact Protocol.Shared.base_ordered hp hX hf rows init words
        hu e f a b l con ca cb base ne
  by_cases gw : l.space = .global
  · exfalso
    obtain ⟨_,we,wf,ie,jf,hw,_⟩ := con
    cases we <;> cases wf
    · simp at hw
    · have inp := gr e a l ie ca gw
      exact nub ⟨Q,f,b,l,hp,jf,cb,gw,inp.2.1,inp.2.2⟩
    · have inp := gr f b l jf cb gw
      exact nub ⟨Q,e,a,l,hp,ie,ca,gw,inp.2.1,inp.2.2⟩
    · obtain ⟨i,pc,bs,rfl,geti,si⟩ := Protocol.Shared.global_writer hp hX ie (ca.1.symm.trans gw)
      obtain ⟨j,pc',bs',rfl,getj,sj⟩ := Protocol.Shared.global_writer hp hX jf
        (cb.1.symm.trans gw)
      have site : ∀ {p}, p ∈ Protocol.Shared.outputSites → Protocol.Shared.IsStoreSite p := by
        intro p hp'
        simp only [Protocol.Shared.outputSites, List.mem_cons, List.mem_map, List.mem_range] at hp'
        rcases hp' with rfl | ⟨n,hn,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨n,hn⟩,rfl⟩
      obtain ⟨same,fp⟩ := Protocol.Shared.store_pair hp hX hf geti getj (site si) (site sj) ca cb
      exact guard ⟨fp,Or.inl ⟨i,j,rfl,rfl,same⟩,Iff.rfl,a,b,rfl,rfl,fp⟩
  · have off : ¬(Iface.InRole L l ∨ Iface.InQ L l ∨ Iface.InKv L l ∨ Iface.InBase L l) :=
      fun x => reg (by rcases x with x|x|x|x <;> simp [x])
    obtain ⟨_,we,wf,ie,jf,hw,_⟩ := id con
    have scratch : Iface.InCount L l ∨ Iface.InScratch L l := by
      cases we <;> cases wf
      · simp at hw
      · exact Protocol.Shared.write_place hp hX hf jf cb gw off
      · exact Protocol.Shared.write_place hp hX hf ie ca gw off
      · exact Protocol.Shared.write_place hp hX hf ie ca gw off
    exact Protocol.Shared.scratch_ordered hp hX hf
      (Protocol.Shared.warp_stores_equal hp hX hf (Protocol.Shared.alpha_agree hp hX hf))
      e f a b l con ca cb scratch ne

theorem Safe.noRace (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ¬ Race L X := by
  rintro ⟨e,f,a,b,l,con,size,ca,weak,left,right,ne⟩
  have cb := (size.covers l).mp ca
  exact (Safe.ordered hp hX hf rows init words hu gr nub con ca cb ne
    fun ⟨_,ms⟩ => weak ms).elim left right
end

section -- NoMixed
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- No mixed-size conflict: pairs of different footprints pass the guard of
`Safe.ordered`. -/
theorem Safe.noMixed (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : ¬ HasUb X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ¬ Mixed L X := by
  rintro ⟨e,f,a,b,l,con,diff,ca,cb,left,right⟩
  have ne : ¬ SameValueWrites X e f a b := fun ⟨_,_,eq,_⟩ => diff eq
  exact (Safe.ordered hp hX hf rows init words (.of_noUb hu) gr nub con ca cb ne
    fun ⟨eq,_⟩ => diff eq).elim left right
end

section -- NoUninit
open PTX

theorem Safe.noUninit {L X} (init : Protocol.Mbar.InitRows L X) : ¬ MbarUninit L X := by
  rintro ⟨i,l,use,ordinary,missing⟩
  obtain ⟨ev, he, operand⟩ := RowCert.usesMbar_mbarOf use
  apply missing (init.publication he operand ?_)
  intro c hc
  exact ordinary c ⟨ev.pc, by simpa only [← hc] using he⟩
end

section -- NoUnalloc
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noUnalloc (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (gr : Iface.GlobalReads Q X)
    (placed : Protocol.Shared.OutputPlaced Q X) : ¬ Unalloc m X := by
  rintro (⟨ref,a,l,⟨w,hi⟩|⟨i,bs,-,pc,nc⟩,cov,none⟩|⟨e,mb,l,hu,cov,none⟩)
  · cases w
    · exact Protocol.Alloc.read_alloc hp hX hf gr hi cov none
    · exact Protocol.Alloc.write_alloc hp hX hf placed hi cov none
  · exact Lib.no_nc hX nc
  · obtain ⟨c,hc,j,rfl⟩ := Protocol.Alloc.mbar_operand hX rows init hu
    have off : ∀ j : Fin 12, 213216 ≤ MbarRow.initOffset j ∧ MbarRow.initOffset j + 8 ≤ 213336 :=
      by decide
    obtain ⟨hs,hcc,lo,hi⟩ := cov
    have := off j
    dsimp only at hs hcc lo hi
    exact Protocol.Alloc.shared_alloc hp hs (hcc ▸ hc) (by omega)
      (by simp only [sharedBytes]; omega) none
end

section -- NoCtaBar
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noCtaBar (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (safe : ¬ Race L X) : ¬ CtaBarFault L X :=
  Protocol.Bar.no_cta_bar_fault hp hX hf words safe
end

section -- NoBarMismatch
open PTX

private def signature (p : Nat) : Nat × Option Nat :=
  if p ∈ BarRow.fullZeroSites then (0,none)
  else if p ∈ BarRow.halfZeroSites then (0,some 128) else (1,none)

private theorem bar_signature {Q L m X i pc id cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.IsBarrier i id cnt pc) :
    (id,cnt)=signature pc ∧ (kernel.alignedAt pc=false → (id,cnt)=(1,none)) := by
  have single : Lib.barOneSites.all (fun p => decide (signature p=(1,none)))=true := by decide
  have full : BarRow.fullZeroSites.all (fun p =>
      decide (signature p=(0,none)) && kernel.alignedAt p)=true := by decide +kernel
  have half : BarRow.halfZeroSites.all (fun p =>
      decide (signature p=(0,some 128)) && kernel.alignedAt p)=true := by decide +kernel
  rcases (Lib.recorded_bar hX hp.block he).2 with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩
  · exact ⟨(of_decide_eq_true (List.all_eq_true.mp single pc p)).symm,fun _ => rfl⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp full pc p)
    exact ⟨(of_decide_eq_true a).symm,fun no => by rw [no] at b; cases b⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp half pc p)
    rw [hp.block]
    exact ⟨(of_decide_eq_true a).symm,fun no => by rw [no] at b; cases b⟩

/-- Only barrier 1 can be unaligned. Different recorded operands therefore
imply distinct instruction positions with an aligned participant. -/
public theorem Safe.noBarMismatch {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (aligned : ¬ AlignedMismatch L kernel X) :
    ¬ BarMismatch L X := by
  rintro (⟨g,h,i,j,id,id',cnt,cnt',p,q,warp,left,right,ord,bad⟩|arr)
  · obtain ⟨a,ua⟩ := bar_signature hp hX left
    obtain ⟨b,ub⟩ := bar_signature hp hX right
    have ne : (id,cnt)≠(id',cnt') := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp at bad
    apply aligned
    refine ⟨.bar,.inl ⟨(g,i),(h,j),p,q,_,_,warp,left,right,rfl,rfl,ord,?_,.inl ?_⟩⟩
    · change (kernel.alignedAt p || kernel.alignedAt q)=true
      cases ep : kernel.alignedAt p <;> cases eq : kernel.alignedAt q <;> try rfl
      exact (ne ((ua ep).trans (ub eq).symm)).elim
    · rintro rfl
      exact ne (a.trans b.symm)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := arr
    cases (Lib.recorded_bar hX hp.block he).1
end

section -- NoWarpDivergence
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **ERR-NONUNIFORM-GUARD**: the six guarded `tcgen05` instructions have warp-uniform guards, and
the poll branches are exempted or ordered. -/
theorem Safe.noWarpDivergence (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  WarpVisits.not_warpDivergent_synced Lib.lane_ok
    (Lib.not_divergentAt (by rw [hp.ntid,hp.block]) hp.block)
    Lib.localLands (Protocol.Warp.poll_synced hp hX hf rows)
end

section -- NoTensor
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- Every KV element, including a descriptor fill, has a scalar byte. -/
theorem Safe.noTensor (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : ¬ TensorUnsafe X := by
  rintro ⟨i,obs,slot,content,atIssue,wrote,missing⟩
  obtain ⟨⟨_,pc,event⟩,valid,_⟩ := hX.tensor i obs atIssue
  have descriptor := Protocol.Shared.tensor_map hp hX event
  have mode := congrArg (fun d : (n : Nat) × TensorDescriptor.Descriptor n =>
    (d.2.fill,d.2.format)) descriptor
  obtain ⟨fill,fmt⟩ := Prod.mk.inj mode
  change obs.spec.descriptor.fill=.zero at fill
  change obs.spec.descriptor.format=.bf16 at fmt
  have src := valid.writes slot content wrote
  unfold TensorCopy.source at src
  cases h : obs.spec.globalAddress slot with
  | some addr =>
    simp only [h] at src
    obtain ⟨_,_,rfl⟩ := src
    cases missing
  | none =>
    simp only [h,fill] at src
    subst content
    simp [TensorCopy.Content.byte,fmt,TensorCopy.zeroValue] at missing
end

section -- NoTensorAllocation
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The box origin of the 20 tensor loads (12 preloads and 8 worker copies, all through the one
map) is inside it: each is the copy of a box of a slab that exists. The kernel has no tensor store
and no prefetch. -/
theorem Safe.noTensorAllocation (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ TensorAllocationUnsafe L m X := by
  rintro ⟨i,⟨a,s,⟨pc,hi⟩,-,oob,-⟩|⟨a,s,⟨pc,hi⟩,-⟩|⟨a,s,⟨pc,hi⟩,-⟩⟩
  · obtain ⟨r, sl, kvh, isV, hh, dst, bar, hr, hs, hk, hV, hH, -, rfl⟩ :=
      Protocol.Shared.kv_copy_form hp hX hf hi
    exact Lib.kvbox_noOob hp hr hs (by unfold kvHeads at hk; omega) hV hH _ _ _ oob
  · exact Lib.no_tensorStore hX hi
  · exact Lib.no_tensorPrefetch hX hi
end

section -- NoSharedLifetime
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noSharedLifetime (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : ¬HasUb X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  Protocol.Life.no_sharedLifetime hp hX hf rows base
    (Protocol.Life.load_notified hX
      (Protocol.Life.load_observed hp hX hf rows init (NoUbOutside.of_noUb hu)))
    (Protocol.Life.mma_finished hp hX hf rows init base)
    (Protocol.Life.commit_finished hp hX hf rows init
      (Protocol.Life.score_observed hp hX hf rows init fun _ => NoUbLane.of_noUb hu _))
end

section -- NoTmemAccess
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemAccess (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  Tmem.AccessCp.no_access_unsafe_cp hX (Export.tmem_facts hp hX hf base)
    (Tmem.access_info hp hX hf base)
    ⟨fun hop => Tmem.alloc_before hp hX hf hop,
      fun hd hc => Tmem.ldst_before_dealloc hp hX hf safe base hd hc⟩
    (Tmem.async_done hp hX hf rows init base)
end

section -- NoTmemRelease
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemRelease (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ Tmem.Pair.ReleaseUnsafe L X :=
  Tmem.One.no_release_unsafe hX (Export.tmem_facts hp hX hf base)
end

section -- NoTmemResource
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemResource (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ Tmem.Pair.ResourceUnsafe L X :=
  Tmem.One.no_resource_unsafe hX (Export.tmem_facts hp hX hf base)
end

section -- NoTmemWrites
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemWrites (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ TcMma.WritesUnsafe L X :=
  Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
    (Tmem.pv_store_order hp hX hf safe base rows init)
end

section -- NoRegister
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem fold_val : ∀ (l : List Event) (old : Option Nat),
    (∀ ev ∈ l, ∀ inc n inst, ev.kind = .setMaxReg inc n inst → n = 24 ∨ n = 256) →
    (∀ w, old = some w → w = 24 ∨ w = 256) → ∀ v,
    l.foldl (fun old ev => match ev.kind with | .setMaxReg _ n _ => some n | _ => old) old
      = some v → v = 24 ∨ v = 256
  | [], old, _, ok, v, h => ok v h
  | ev :: rest, old, all, ok, v, h => by
    simp only [List.foldl_cons] at h
    refine fold_val rest _ (fun e mem => all e (List.mem_cons_of_mem _ mem)) (fun w hw => ?_) v h
    obtain ⟨pc,k⟩ := ev
    cases k <;> simp only at hw
    · exact all _ (List.mem_cons_self ..) _ _ _ rfl |>.imp (fun h => by simp_all)
        (fun h => by simp_all)
    all_goals exact ok w hw

private theorem prior_val (hX : Consistent L kernel Assumptions.all m X) {e : EvId} {v : Nat}
    (h : SetMaxNReg.prior X e = some v) : v = 24 ∨ v = 256 := by
  unfold SetMaxNReg.prior at h
  refine fold_val _ none ?_ (by simp) v h
  intro ev mem inc n inst kind
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp ((List.take_sublist _ _).subset mem)
  obtain ⟨pc,k⟩ := ev
  change k = _ at kind
  subst kind
  have := Export.request_value hX (g := e.1) (k := j) get
  rcases Lib.requestAt_cases this with ⟨-,h⟩ | ⟨-,h⟩ <;> simp [h]

private theorem arrival_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {h k r : Nat} (hr : r < ((X.tr h).take k).countP (Execution.isBarId 1)) :
    ∃ j pc, j < k ∧ X.IsBarrier (h,j) 1 none pc ∧
      ((X.tr h).take j).countP (Execution.isBarId 1) = r := by
  obtain ⟨j,e,hj,hq,hcnt⟩ := NamedBar.exists_ordinal (Execution.isBarId 1) _ hr
  rw [List.getElem?_take] at hj
  split at hj
  · rename_i hjk
    obtain ⟨pc,cnt,md,rfl⟩ := NamedBar.isBarId_form hq
    rw [List.take_take,Nat.min_eq_left (by omega)] at hcnt
    have hget : X.get (h,j) = some ⟨pc,.bar 1 cnt md⟩ := hj
    obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block hget
    exact ⟨j,pc,hjk,hget,hcnt⟩
  · cases hj

/-- **ERR-SETMAXNREG**: no register request is illegal. -/
theorem Safe.noRegister (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : ¬ SetMaxNReg.UnsafeAt Assumptions.all L X := by
  have hb : L.block = 256 := hp.block
  have words : RoleBytes L X := fun he => Protocol.Shared.role_bytes hp hX he
  rintro ⟨⟨g,k⟩,pc,inc,n,inst,req,c1 | c2 | c3 | c4⟩
  · obtain ⟨v,hv,lt⟩ := c1
    have val := Export.request_value hX req
    have pv := prior_val hX hv
    rcases Lib.requestAt_cases val with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at lt <;> omega
  · simp only [hb] at c2
    omega
  · obtain ⟨⟨h,j⟩,pc',inc',n',inst',sg,req',ord,ne⟩ := c3
    have l1 := Export.ledger_event hp hX words req (fun _ => nofun)
    have l2 := Export.ledger_event hp hX words req' (fun _ => nofun)
    have g1 := Export.request_group hp hX hf words req
    have g2 := Export.request_group hp hX hf words req'
    have v1 := Export.request_value hX req
    have v2 := Export.request_value hX req'
    have grp : g % L.block / 128 = h % L.block / 128 := sg.2
    have eqn : ((X.tr g).take k).countP SetMaxNReg.isRequest =
        ((X.tr h).take j).countP SetMaxNReg.isRequest := ord
    rw [hb] at grp
    have same : Lib.requestSched pc = Lib.requestSched pc' := by
      rcases g1 with ⟨a1,d1⟩ | ⟨a1,d1⟩ <;> rcases g2 with ⟨a2,d2⟩ | ⟨a2,d2⟩
      · rw [Lib.dataReq_sched d1,Lib.dataReq_sched d2]
      · rw [hb] at a1 a2; omega
      · rw [hb] at a1 a2; omega
      · rw [eqn] at l1
        exact Lib.worker_class d1 d2 l1 l2
    rw [Lib.requestAt_sched (by rcases g1 with ⟨_,d⟩ | ⟨_,d⟩ <;> first
      | exact Lib.dataReq_mem d | exact Lib.workerReq_mem d)] at v1
    rw [Lib.requestAt_sched (by rcases g2 with ⟨_,d⟩ | ⟨_,d⟩ <;> first
      | exact Lib.dataReq_mem d | exact Lib.workerReq_mem d)] at v2
    rw [same] at v1
    have both := (Option.some.inj v1).symm.trans (Option.some.inj v2)
    simp only [Prod.mk.injEq] at both
    rcases ne with ne | ne
    · exact ne both.1
    · exact ne both.2
  · obtain ⟨exempt,pos,hall⟩ := c4
    apply hall
    have hne : pc ≠ 2337 := fun h => Lib.head_exempt (h ▸ exempt)
    have led := Export.ledger_event hp hX words req (fun _ => nofun)
    have mem : pc ∈ Lib.requestPcs := by
      rcases Export.request_group hp hX hf words req with ⟨_,d⟩ | ⟨_,d⟩
      exacts [Lib.dataReq_mem d,Lib.workerReq_mem d]
    have posr : 0 < ((X.tr g).take k).countP SetMaxNReg.isRequest := pos
    have shape := Lib.ledger_request led mem hne posr
    have klen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp req).1
    set c := ((X.tr g).take k).countP (Execution.isBarId 1) with hc
    set r := ((X.tr g).take k).countP SetMaxNReg.isRequest with hr
    obtain ⟨i,pci,hik,hbg,hgi⟩ := arrival_before hp hX (h := g) (k := k) (r := c-1) (by omega)
    have hpass : i + 1 < (X.tr g).length := by omega
    intro h hh sg
    have hcta : h / L.block = g / L.block := sg.1.2.2.symm
    have exited : (∃ j pcx, X.get (h,j) = some ⟨pcx,.exit⟩) →
        ∃ i' pc', X.IsBarrier (h,i') 1 none pc' ∧ ((X.tr h).take i').countP (Execution.isBarId 1) =
          ((X.tr g).take i).countP (Execution.isBarId 1) := by
      rintro ⟨j',pcx,hex⟩
      have three := Export.exit_barriers hp hX words hex
      obtain ⟨i',pc',-,hb',hc'⟩ := arrival_before hp hX (h := h) (k := j') (r := c-1) (by omega)
      exact ⟨i',pc',hb',hc'.trans hgi.symm⟩
    obtain ⟨i',pc',hbh,hord⟩ := Protocol.Bar.one_member hp hX hbg hpass (g := h) hcta exited
    have hord' : ((X.tr h).take i').countP (Execution.isBarId 1) = c - 1 := by
      simp only at hord
      omega
    have ledh := Export.ledger_event hp hX words hbh (fun _ => nofun)
    have site : pc' ∈ Lib.barOneSites := by
      obtain ⟨_,one | ⟨z,_⟩ | ⟨z,_⟩⟩ := Lib.recorded_bar hX hb hbh
      · exact one.2.2
      all_goals omega
    have nb := Lib.ledger_barrier ledh site
    rw [hord'] at nb
    have enough : r ≤ ((X.tr h).take i').countP SetMaxNReg.isRequest := by
      rcases shape with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have := nb.1 (by omega); omega
      · have := nb.2 (by omega); omega
    obtain ⟨j',ev,hj',hq,hcnt⟩ := NamedBar.exists_ordinal SetMaxNReg.isRequest
      ((X.tr h).take i') (r := r - 1) (by omega)
    rw [List.getElem?_take] at hj'
    split at hj'
    · rename_i hji
      rw [List.take_take,Nat.min_eq_left (by omega)] at hcnt
      obtain ⟨pcr,kd⟩ := ev
      cases kd with
      | setMaxReg inc' n' inst' =>
        refine ⟨j',pcr,inc',n',inst',hj',?_,?_⟩
        · show ((X.tr h).take j').countP SetMaxNReg.isRequest + 1 = r
          omega
        · have hsame : SameCta L h g := ⟨hh,V5.Frame.lt_of_get hX req,hcta⟩
          exact Protocol.Bar.one_baseCausality hp hX hsame hbh hbg hpass
            (by simp only at hord ⊢; omega) hji hik klen
      | _ => simp [SetMaxNReg.isRequest] at hq
    · cases hj'
end

section -- NoAlignedReg
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem Safe.alignedReg (hp : Pre Q L m) (words : RoleBytes L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ AlignedClass.setMaxReg.Divergent L kernel X ∧ ¬ AlignedClass.setMaxReg.Exited L kernel X := by
  have hb : L.block = 256 := hp.block
  constructor
  · rintro ⟨⟨g,k⟩,⟨h,j⟩,pe,pf,ke,kf,hw,he,hf',hme,hmf,hord,-,hne⟩
    obtain ⟨inc,n,inst,rfl⟩ := isRequest_kind hme
    obtain ⟨inc',n',inst',rfl⟩ := isRequest_kind hmf
    have p1 := (Export.request_pc hp hX hf words he).1
    have p2 := (Export.request_pc hp hX hf words hf').1
    have warp : g%L.block/32 = h%L.block/32 := hw.2
    have eqn : ((X.tr g).take k).countP SetMaxNReg.isRequest =
        ((X.tr h).take j).countP SetMaxNReg.isRequest := hord
    rw [warp,eqn] at p1
    rcases hne with hne | hne
    · exact hne (p1.trans p2.symm)
    · exact hne rfl
  · rintro ⟨⟨g,k⟩,⟨h,j⟩,⟨pe,ke⟩,hs,he,hm,-,⟨pcx,hx⟩,hle⟩
    obtain ⟨inc,n,inst,rfl⟩ := isRequest_kind hm
    obtain ⟨-,low,high⟩ := Export.request_pc hp hX hf words he
    obtain ⟨xlow,xhigh⟩ := Export.exit_requests hp hX hf words hx
    have grp : g%L.block/32/4 = h%L.block/32/4 := hs.2
    have part : (X.tr h).countP SetMaxNReg.isRequest ≥
        ((X.tr h).take j).countP SetMaxNReg.isRequest :=
      (List.take_sublist _ _).countP_le
    have hle' : (X.tr h).countP SetMaxNReg.isRequest ≤
        ((X.tr g).take k).countP SetMaxNReg.isRequest := hle
    by_cases d : g%L.block<128
    · have := low d
      have := xlow (by omega)
      omega
    · have := high (by omega)
      have := xhigh (by omega)
      omega
end

section -- NoAligned
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noAligned (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (safe : ¬ Race L X) : ¬ AlignedMismatch L kernel X := by
  rintro ⟨c, hc⟩
  have words : RoleBytes L X := fun he => Protocol.Shared.role_bytes hp hX he
  have none_event (ev : Event) (he : ∃ i, X.get i = some ev) (hm : isCluster ev = true ∨
      isMatrix ev = true) : False := by
    obtain ⟨i, he⟩ := he
    obtain ⟨pc, k⟩ := ev
    rcases hm with hm | hm
    · obtain ⟨op, rfl⟩ := isCluster_kind hm
      exact Lib.noClusterEvent hX he
    · have := Lib.noMatrixEvent hX he
      rw [hm] at this
      cases this
  cases c with
  | tc =>
    rcases hc with hc | hc
    · exact Protocol.Tc.not_divergent hp hX hf safe base hc
    · exact Protocol.Tc.not_exited hp hX hf safe hc
  | bar =>
    rcases hc with hc | hc
    · exact Protocol.Bar.not_divergent hp hX hf words safe hc
    · exact Protocol.Bar.not_exited hp hX hf words hc
  | setMaxReg =>
    rcases hc with hc | hc
    · exact (Safe.alignedReg hp words hX hf).1 hc
    · exact (Safe.alignedReg hp words hX hf).2 hc
  | cluster =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · exact none_event ⟨pe, ke⟩ ⟨e, he⟩ (.inl hme)
    · exact none_event ev ⟨e, he⟩ (.inl hme)
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · exact none_event ⟨pe, ke⟩ ⟨e, he⟩ (.inr hme)
    · exact none_event ev ⟨e, he⟩ (.inr hme)
end

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Safe.Late -/

section

public section

/-! # Consolidated Inkling `Top/Safe/Late` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top

section -- ValEnv
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The environment of the value inductions**: base words, role bytes, acyclic Tensor Core order,
safe writes, the allocation facts and the form of the K and V copies. -/
theorem Safe.valEnv (hp : Pre Q L m) {X : Execution} (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) :
    Iface.BaseRead L X ∧ RoleBytes L X ∧ SyncGuarded L kernel X ∧ TcMma.WritesSafe L X ∧
      Tmem.One.Tmem1Facts L X 0 ∧ Tmem.AccessCp.AsyncDoneDealloc L X ∧ Iface.KvCopyForm Q L X := by
  have base : Iface.BaseRead L X := Protocol.Shared.base_read hp hX hf
  have hws : TcMma.WritesSafe L X := not_not.mp
    (Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
      (Tmem.pv_store_order hp hX hf safe base rows init))
  exact ⟨base, fun h => Protocol.Shared.role_bytes hp hX h, Safe.guarded hp hX hf rows init, hws,
    Export.tmem_facts hp hX hf base, Tmem.async_done hp hX hf rows init base,
    Protocol.Shared.kv_copy_form hp hX hf⟩
end

section -- PWords
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Every word a score load returns is a number** (`ld_s_fl`). -/
theorem Safe.scoreWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x := fun g k a vals sh he => by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  exact ld_s_fl hp hX hf hou safe base rows init hG hws ht hmd words nub form he

/-- **The probability store writes pairs of `bf16` numbers**: the score loads return numbers
(`ld_s_fl`), so the words the shuffles of pc 1838 send and bring are numbers or `-inf`
(`shfl5_ni`), and the value thread's pack of the exponentials is typed (`pword_event`). -/
theorem Safe.pWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.PWords X := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro t sk a vals sh get
  exact Softmax.Export.pword_event hp hX hf (hS t)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1) get
end

section -- Rescale
open PTX Protocol.Values PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The elements the MMAs read** are numbers, given the words of the rescale stores they read
(the probability words are proved). -/
theorem Safe.elementsOf (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {Dom : EvId → Prop}
    (store : ∀ {i src cell old}, Dom i → X.MmaReadCell i cell → ReadSource L X .acc src i cell →
      StoreValue L X src cell old → ∃ r : ℝ, valFloat .f32 old = .ok r) : Elements Dom L X := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  exact
    { b := fun _ hi _ hops hrow hk => elements_b hp hX hf rows init words hou nub form base hi hops
        hrow hk
      q := fun _ hi hat _ hops hrow hk => elements_q hp hX hf (query_tile hp hX hf words) base hi
        hat hops hrow hk
      p := fun _ hi hat _ hops hrow hk => p_element hp hX hf hou safe base rows init hG hws ht hmd
        (Safe.pWords hp hX hf hou safe rows init nub) hi hat hops hrow hk
      store := store }

/-- **The rescale store writes f32 numbers**, as `.float` words. -/
theorem Safe.rescaleFloat (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {t sk a vals sh}, X.get (t, sk) = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have key := Frame.values_by_tcStep hX hG
    (fun i => ∀ {a vals sh}, X.get i = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) ?_
  · exact fun {t sk a vals sh} get => key (t, sk) _ get get
  intro ⟨g, k⟩ e he IH a vals sh get
  refine Softmax.Export.rescale_event hp hX
    (fun lane => Protocol.Shared.roundWords_ni hp hX hf hS lane) ?_ get
  intro j hj a' ov sh' hg x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have po : Relation.TransGen (TcStep L X) (g, j) (g, k) :=
    .single (.inl (.single (.inl (po_of_not_access rfl hj (List.getElem?_eq_some_iff.mp get).1
      (by simp [get, Event.acc])))))
  obtain ⟨r, hr⟩ := ld_o_word hp hX hf hou safe base rows init hG hws ht hmd hg (.inl rfl) hi
    (Safe.elementsOf hp hX hf hou safe rows init nub fun {i src cell old} hd hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst =>
        IH src _ hst (((readSource_acc.mp hs).2.2.1.tcStep.trans hd).trans po) hst)
    fun src hsrc _ _ _ hst => IH src _ hst (hsrc.trans po) hst
  rw [List.getElem?_eq_getElem hi] at hr
  exact ⟨r, Option.some.inj hr⟩

/-- **The rescale store writes numbers** (`Iface.RescaleWords`). -/
theorem Safe.rescaleWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.RescaleWords X :=
  fun {_ _ _ _ _} get v hv =>
    let ⟨r, h⟩ := Safe.rescaleFloat hp hX hf hou safe rows init nub get v hv
    ⟨r, by rw [h]; rfl⟩
end

section -- Completed
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Every completed MMA's unmasked result cells have a derived value.** -/
theorem Safe.completed (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    Safe.Completed L X := by
  have hou : NoUbOutside L X := .of_noUb hu
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  have W := @Safe.rescaleFloat _ _ _ hp _ hX hf hou safe rows init nub
  have E : Elements (fun _ => True) L X :=
    Safe.elementsOf hp hX hf hou safe rows init nub fun _ hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst => W hst
  intro i d s acc mask hi hd c ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
  obtain ⟨g, k⟩ := i
  obtain ⟨r, hr⟩ := results hp hX hf hou safe base rows init hG hws ht hmd E
    (fun _ _ _ _ _ _ _ => trivial) k g d2 s2 a2 m2 r2 c2 c
    trivial hi2 hp2 hd
  exact ⟨_, hr⟩
end

section -- NoTmemReads
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemReads (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ TcMma.ReadsUnsafe L X :=
  Tmem.reads_safe hp hX hf safe base rows init
end

section -- LateOWord
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words of the accumulator loads are `.f32` numbers.** -/
theorem Safe.ldOFloat (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {g k pc a vals sh}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hpc : pc = 2260 ∨ pc = 2607) :
    ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨r, hr⟩ := ld_o_word hp hX hf hou safe base rows init hG hws ht hmd he hpc hj
    (Safe.elementsOf hp hX hf hou safe rows init nub fun {i src cell old} hd hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst =>
        Safe.rescaleFloat hp hX hf hou safe rows init nub hst)
    fun src _ _ _ _ hst => Safe.rescaleFloat hp hX hf hou safe rows init nub hst
  rw [List.getElem?_eq_getElem hj] at hr
  exact ⟨r, Option.some.inj hr⟩
end

section -- LateBfly
open PTX Softmax.Export

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words the `bfly` shuffles bring in, and the scratch word of pc 2252, are `.f32` data of
four bytes** (`Iface.LateValues.bfly`, `Iface.LateValues.ld`). -/
theorem Safe.bflyLd (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    (∀ {g k pc mode a b c recv ok}, X.get (g, k) = some ⟨pc, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → pc ∈ Iface.bflyPcs → Ref.Epilogue.D32 recv) ∧
    ∀ {g k a bs}, X.get (g, k) = some ⟨2252, .rd a bs⟩ → g % L.block < 128 →
      ∃ v, rebuild 3 bs = .ok v ∧ Ref.Epilogue.D32 v := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2 :=
    fun _ _ lane => Protocol.Shared.roundWords_ni hp hX hf hS lane
  have h5 : ∀ {g}, g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv :=
    fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1
  have agree : ∀ n, Protocol.Shared.StoreAgree L X n :=
    fun _ => Protocol.Shared.StoreAgree.of_safe hX safe
  have equal : Protocol.Shared.WarpStoresEqual L X :=
    Protocol.Shared.warp_stores_equal hp hX hf (Protocol.Shared.alpha_agree hp hX hf)
  have s53 : ∀ {g k mode a b c recv ok}, X.get (g, k) = some ⟨2253, .shfl mode a b c recv ok⟩ →
      Ref.Epilogue.D32 a := fun get => by
    obtain ⟨j, ac, bs, -, rd, ha, -⟩ := word_data hp hX get
    rw [ha]
    exact Protocol.Values.scratch_dat hp hX hf agree equal hR rd
  have r53 : ∀ {g k mode a b c recv ok}, X.get (g, k) = some ⟨2253, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → Ref.Epilogue.D32 recv := fun get lane => by
    obtain ⟨-, -, -, -, -, -, rfl, rfl, rfl⟩ := word_data hp hX get
    obtain ⟨j, b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    exact s53 got
  have stg : ∀ kk, kk ≤ 3 → ∀ {g k mode a b c recv ok},
      X.get (g, k) = some ⟨2242 + 2 * kk, .shfl mode a b c recv ok⟩ → g % L.block < 128 →
      Ref.Epilogue.D32 recv := fun kk hk {_ _ _ _ _ _ _ _} get lane => by
    obtain ⟨rfl, rfl, rfl⟩ := stage_shape hp hX hk get
    obtain ⟨-, d⟩ := stage_dat hp hX hf hR kk hk _ _ _ _ lane ⟨_, get⟩
    exact d
  refine ⟨?_, fun rd _ => Protocol.Values.scratch_rebuild hp hX hf agree equal hR rd⟩
  intro g k pc mode a b c recv ok get lane hpc
  simp only [Iface.bflyPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, hr⟩ := Protocol.Shared.shfl5_ni hp hX hf hS lane get
    exact dat32_of_ni hr
  · obtain ⟨rfl, rfl, rfl, -⟩ := sent_sum hp hX hf (hS g) (@h5 g) get
    obtain ⟨j, b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨-, -, -, hs⟩ := sent_sum hp hX hf (hS _) (@h5 _) got
    exact dat32_of_fl hs
  · exact (stg 0 (by omega) get lane)
  · exact (stg 1 (by omega) get lane)
  · exact (stg 2 (by omega) get lane)
  · exact (stg 3 (by omega) get lane)
  · exact (r53 get lane)
  · obtain ⟨rfl, rfl, rfl⟩ := shuffle_2255_shape hp hX get
    obtain ⟨j, ac, bs, p, ok1, rfl, rd, sh, -, -, -⟩ := rescale_data hp hX get
    obtain ⟨j', b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨j2, ac2, bs2, p2, ok2, rfl, rd2, sh2, ha2, -, -⟩ := rescale_data hp hX got
    exact (ha2 ▸ Lib.minWord_dat (Protocol.Values.scratch_dat hp hX hf agree equal hR rd2)
      (r53 sh2 low))


/-- **The words the `bfly` shuffles bring in are `.f32` data of four bytes.** -/
theorem Safe.bfly (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {g k pc mode a b c recv ok}, X.get (g, k) = some ⟨pc, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → pc ∈ Iface.bflyPcs → Ref.Epilogue.D32 recv := by
  obtain ⟨h, -⟩ := Safe.bflyLd hp hX hf hou safe rows init nub
  exact h

/-- **The scratch word of pc 2252 is `.f32` data of four bytes.** -/
theorem Safe.ldWord (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {g k a bs}, X.get (g, k) = some ⟨2252, .rd a bs⟩ → g % L.block < 128 →
      ∃ v, rebuild 3 bs = .ok v ∧ Ref.Epilogue.D32 v := by
  obtain ⟨-, h⟩ := Safe.bflyLd hp hX hf hou safe rows init nub
  exact h
end

section -- LateDecl
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The scale multiplication of pc 601 is not declined.** -/
theorem Safe.declScale (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g t, Iface.LaneState L X g t → t.pc = 601 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none :=
  fun _ _ hl hpc _ hc => Softmax.Export.scale_decl hp hX hl hpc hc

/-- **The rescale multiplications of pcs 2262 to 2325 are not declined.** -/
theorem Safe.declRescale (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2262 ≤ t.pc → t.pc ≤ 2325 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl h1 h2 i hc
  exact Softmax.Export.rescale_decl hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    (fun k a vals sh he x hx => by
      obtain ⟨r, rfl⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he (Or.inl rfl) x hx
      exact has_float_fl r)
    lane hl h1 h2 hc

/-- **The rescale difference and products of pcs 1842, 1843 and 1848 are not declined.** -/
theorem Safe.declAlpha (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 1839 ≤ t.pc → t.pc ≤ 1848 →
      (t.pc = 1842 ∨ t.pc = 1843 ∨ t.pc = 1848) →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t _ hl h1 h2 h3 i hc
  exact Softmax.Export.alpha_decl hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    hl h1 h2 h3 hc

/-- **The sums of the exponentials, their halves and the row sum (pcs 2201 to 2235) are not
declined.** -/
theorem Safe.declSum (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2201 ≤ t.pc → t.pc ≤ 2235 →
      Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have h5 : ∀ {g}, g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv :=
    fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1
  intro g t lane hl h1 h2 hd i hc
  by_cases h3 : t.pc ≤ 2233
  · have hdo : Iface.declineOp i.op = true := by
      simp only [Iface.declinePc, hc, Bool.and_eq_true] at hd
      exact hd.2
    exact Softmax.Export.sum_decl hp hX hf (hS g) (h5 (g := g)) hl h1 h3 hc hdo
  · have h4 : t.pc = 2235 := by
      have : t.pc ≠ 2234 := fun h => by
        rw [h] at hd
        exact absurd hd (by decide +kernel)
      omega
    refine Softmax.Export.sum_add_decl hp hX hf (hS g) (h5 (g := g)) ?_ hl h4 hc
    intro k mode sent b c recv ok get
    obtain ⟨rfl, rfl, rfl, -⟩ := Softmax.Export.sent_sum hp hX hf (hS g) (h5 (g := g)) get
    obtain ⟨j, b', c', r', o', got, low, -⟩ :=
      Softmax.Export.late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨-, -, -, hs⟩ := Softmax.Export.sent_sum hp hX hf (hS _) (h5 (g := _)) got
    exact hs

private theorem declinePc_scan : Lib.scanCode (fun pc ins =>
    !(((decide (574 ≤ pc) && decide (pc < 2331)) || (decide (2560 ≤ pc) && decide (pc < 2853))) &&
      !Assumptions.emuSites.contains pc && Iface.declineOp ins.op) ||
      decide (pc = 601 ∨ pc = 1842 ∨ pc = 1843 ∨ pc = 1848 ∨ (2201 ≤ pc ∧ pc ≤ 2235) ∨
        (2262 ≤ pc ∧ pc ≤ 2325) ∨ (2642 ≤ pc ∧ pc ≤ 2673))) kernel.code 0 = true := by
  decide +kernel

/-- The pcs of the arithmetic without a rounding modifier are in these groups. -/
theorem declinePc_range (pc : Nat) (h : Iface.declinePc pc = true) :
    pc = 601 ∨ pc = 1842 ∨ pc = 1843 ∨ pc = 1848 ∨ (2201 ≤ pc ∧ pc ≤ 2235) ∨
      (2262 ≤ pc ∧ pc ≤ 2325) ∨ (2642 ≤ pc ∧ pc ≤ 2673) := by
  cases hc : kernel.code[pc]? with
  | none => simp [Iface.declinePc, hc] at h
  | some ins =>
    have := Lib.scanCode_get declinePc_scan hc
    simp only [Iface.declinePc, hc] at h
    rw [Nat.zero_add] at this
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- **The ideal-real rule does not decline `add`, `sub` and `mul`** (`noDecline`), from the
groups of pcs, the last (the epilogue's products) given. -/
theorem Safe.noDeclineOf (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (epi : ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2642 ≤ t.pc → t.pc ≤ 2673 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  intro g t lane hl hd i hc
  rcases declinePc_range _ hd with h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Safe.declScale hp hX g t hl h i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inl h) i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inr (.inl h)) i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inr (.inr h)) i hc
  · exact Safe.declSum hp hX hf hou safe rows init nub g t lane hl h1 h2 hd i hc
  · exact Safe.declRescale hp hX hf hou safe rows init nub g t lane hl h1 h2 i hc
  · exact epi g t lane hl h1 h2 i hc
end

section -- LateExp2
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The input of each software `exp2` block is a real or `-inf`**
(`Iface.LateValues.exp2`). -/
theorem Safe.exp2 (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → emuSites.contains t.pc = true →
      t.sub = 0 → t.acc = [] → ∀ asg, matchEmu emuBody (kernel.code.drop t.pc) [] = some asg →
        ∃ x : EReal, readERealOpnd t .f32 (.reg (emuReg asg .x)) = some (.ok x) ∧ x ≠ ⊤ := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl hs _ _ asg hasg
  exact Softmax.Export.exp2_state hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    hl hs asg hasg
end

section -- LateHalf
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The registers a pack, unpack or widening of the bias path reads hold halves**
(`Iface.LateValues.half`). -/
theorem Safe.half (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.halfPc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → ∀ srcs, Iface.halfSrcs i.op = some srcs →
        ∀ r, .reg r ∈ srcs → ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl
  exact Softmax.Export.half_late hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    lane hl
end

section -- LatePack
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Both operands of a pack `cvt.rn.bf16x2.f32` read as extended reals**
(`Iface.LateValues.pack`). -/
theorem Safe.pack (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.packPc t.pc = true →
      ∀ c, kernel.code[t.pc]? = some ⟨none, .cvt c⟩ → ∀ r ∈ c.srcs, ∀ a, r = .reg a →
        ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x) := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl hpc c hc
  exact Softmax.Export.pack_late hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    lane hl hpc c hc
end

section -- LateRcpField
open PTX PTX.Assumption

variable {L : Launch} {X : Execution}

/-- **The operand of `rcp.approx` (pc 2602, register 1762) is not a zero**
(`Iface.LateValues.rcp`). -/
theorem Safe.rcp :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → t.pc = 2602 →
      ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0 :=
  fun _ _ _ hl hpc => Softmax.Export.rcp_late hl hpc
end

section -- LateLd
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words of the `tcgen05.ld` are `.f32` data of four bytes**
(`Iface.LateValues.tcLd`). -/
theorem Safe.tcLd (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {g k pc a vals sh}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hpc : pc ∈ Iface.tcLdPcs) :
    ∀ v ∈ vals, Ref.Epilogue.D32 v := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  simp only [Iface.tcLdPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | h
  · obtain ⟨r, hr⟩ := ld_s_word hp hX hf hou safe base rows init hG hws ht hmd words nub form
      he hj
    rw [List.getElem?_eq_getElem hj] at hr
    rw [Option.some.inj hr]
    exact Proof.d32_float r
  · obtain ⟨r, hr⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he h _ hv
    rw [hr]
    exact Proof.d32_float r
end

section -- LateValues
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The epilogue's products of pcs 2642 to 2673 are not declined.** -/
theorem Safe.declEpi (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2642 ≤ t.pc → t.pc ≤ 2673 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  intro g t _ hl h1 h2 i hc
  exact Softmax.Export.epi_decl
    (fun k a vals sh he x hx => by
      obtain ⟨r, rfl⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he (Or.inr rfl) x hx
      exact has_float_fl r)
    (fun _ hs hpc => Softmax.Export.rcp_word hs hpc) hl h1 h2 hc

/-- **The ideal-real rule does not decline `add`, `sub` and `mul`**
(`Iface.LateValues.noDecline`). -/
theorem Safe.noDecline (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none :=
  Safe.noDeclineOf hp hX hf hou safe rows init nub (Safe.declEpi hp hX hf hou safe rows init nub)

/-- **The value facts of the softmax and epilogue data lanes** (`Iface.LateValues`). -/
theorem Safe.lateValues (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.LateValues L X where
  exp2 := Safe.exp2 hp hX hf hou safe rows init nub
  rcp := Safe.rcp
  tcLd := fun he _ hpc => Safe.tcLd hp hX hf hou safe rows init nub he hpc
  noDecline := Safe.noDecline hp hX hf hou safe rows init nub
  pack := Safe.pack hp hX hf hou safe rows init nub
  half := Safe.half hp hX hf hou safe rows init nub
  bfly := fun he lane hpc => Safe.bfly hp hX hf hou safe rows init nub he lane hpc
  ld := fun he lane => Safe.ldWord hp hX hf hou safe rows init nub he lane
end

section -- NoUbLate
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **A data lane has no undefined-behaviour event at a pc from 574 on.** -/
theorem Safe.noUbLate {X : Execution} {g : Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128) {k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hpc : 574 ≤ pc) : False := by
  have nu := Frame5.noUbBefore_of_get hX he
  have hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32) :=
    fun n P w hP hs => Export.bcast_names hp hX hf hP hs lane
  have hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v :=
    fun _ _ _ h => (hv.ld h lane).imp fun _ h => h.1
  classical
  have hP : ∃ i, ∃ ev, X.get (g, i) = some ev ∧ 574 ≤ ev.pc := ⟨k, _, he, hpc⟩
  obtain ⟨e0, h0, hge0⟩ := Nat.find_spec hP
  have hi0k : Nat.find hP ≤ k := Nat.find_min' hP ⟨_, he, hpc⟩
  obtain ⟨j, hj, ej, hej, h573⟩ := Prologue.Export.soft_start hp hX hf base lane h0 hge0
    (fun i hi => nu i (by omega))
  have hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 ej (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u :=
    fun t0 t1 u hr hs hes =>
    Prologue.Export.entry_tags hp hX hf base lane hej h573 (fun i hi => nu i (by omega)) hr hs hes
  by_cases hs : pc < 2565
  · exact Softmax.Export.noUb_soft hp hX hf base hv lane hnames hld (by omega) hej he hs hE
  have hs' : 2565 ≤ pc := by omega
  have hQ : ∃ i, ∃ ev, X.get (g, i) = some ev ∧ 2565 ≤ ev.pc := ⟨k, ⟨pc, .ub f⟩, he, hs'⟩
  obtain ⟨ei, hei, hgei⟩ := Nat.find_spec hQ
  have hik : Nat.find hQ ≤ k := Nat.find_min' hQ ⟨⟨pc, .ub f⟩, he, hs'⟩
  have hi0i : Nat.find hP ≤ Nat.find hQ := Nat.find_min' hP ⟨ei, hei, by omega⟩
  have hat := Softmax.Export.epi_entry hp hX hf base hv lane hnames hld
    (by omega : j < Nat.find hQ) hej hei hgei (fun i' ev h1 h2 hev => by
      by_contra hc
      exact Nat.find_min hQ h2 ⟨ev, hev, by omega⟩) hE
  exact Epilogue.Export.noUb_epi hp hX hf hv lane (fun _ h => h)
    (Epilogue.Export.epiFloat_of hv lane) hnames hik
    hat he
end

section -- NoUb
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Undefined behaviour is in a data lane at a pc from 574 on**: workers never fault, and a data
lane does not in the prologue. -/
theorem Safe.noUbOutside (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    NoUbOutside L X := by
  intro g k pc f he
  have base : Iface.BaseRead L X := Protocol.Shared.base_read hp hX hf
  obtain ⟨lane, -⟩ := Export.ub_past_startup hp hX hf base
    (fun h => Protocol.Shared.role_bytes hp hX h)
    (fun h site => Protocol.Shared.published_counts hp hX h site) he
  refine ⟨lane, ?_⟩
  by_contra hlt
  exact Prologue.Export.noUb_prologue hp hX hf base he lane (by unfold SoftEpiPc at hlt; omega)

theorem Safe.noUb (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hou := Safe.noUbOutside hp hX hf
  obtain ⟨lane, hpc⟩ := hou g k pc f he
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_, by simp [Assumptions.all], h⟩
  have race := Safe.noRace hp hX hf rows init (fun h => Protocol.Shared.role_bytes hp hX h) hou
    (Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)) nub
  exact Safe.noUbLate hp hX hf (Protocol.Shared.base_read hp hX hf)
    (Safe.lateValues hp hX hf hou race rows init nub) lane he hpc
end

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end
