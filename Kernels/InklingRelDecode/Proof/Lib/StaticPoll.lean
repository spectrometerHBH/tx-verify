-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Flow.WaitLoopPcs
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Order.GuardSnoc
public import Kernels.InklingRelDecode.Proof.Lib.NoEvents
public import Lemmas.Flow.WeakAccess
public import Lemmas.Order.Order
public import Kernels.InklingRelDecode.Proof.Lib.Havoc
public import Lemmas.Flow.PollMeet
public import Lemmas.Kernel.Progress.NextEv
public import Lemmas.Protocol.CountNth
import Lemmas.Flow.NotBulk
import Lemmas.Flow.NotWait
import Lemmas.V5.Cert.StaticTc
import Lemmas.Flow.SegPieces
import Lemmas.Flow.ReturningPrefix

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

@[expose] def pollSites : List Nat := [1257,2239,2374,2462,2510,2565]

private theorem sites : OpPcsFast kernel.code pollOp pollSites = true := by decide +kernel

private def spin (K : Kernel) (pc : Nat) : Bool :=
  (K.spinExit? pc).isSome && (K.pollDst pc).any K.spinPred

private theorem spins : pollSites.all (spin kernel) = true := by decide +kernel

private theorem canonical {K : Kernel} {pc : Nat} (hx : spin K pc = true) :
    ∃ exit, K.CanonicalSpin pc exit := by
  unfold spin at hx
  cases he : K.spinExit? pc with
  | none => simp only [he,Option.isSome_none,Bool.false_and,Bool.false_eq_true] at hx
  | some ex =>
    cases hd : K.pollDst pc with
    | none => simp only [hd,Option.any_none,Bool.and_false,Bool.false_eq_true] at hx
    | some p =>
      simp only [he,hd,Option.isSome_some,Option.any_some,Bool.true_and] at hx
      exact ⟨ex,he,p,hd,hx⟩

theorem poll_site {L A m X i pc l q ok acq sc} (hX : Consistent L kernel A m X)
    (he : X.get i = some ⟨pc,.wait l q ok acq sc⟩) :
    pc ∈ pollSites ∧ ∃ exit, kernel.CanonicalSpin pc exit := by
  obtain ⟨_,bad⟩ | ⟨_,ins,_,_,hc,hf⟩ := get_source hX he
  · cases bad
  by_cases h : ∃ p b o x a s, ins.op = .mbarWait p b o x a s
  · obtain ⟨p,b,o,x,a,s,hop⟩ := h
    have hpc := OpPcsFast.mem sites hc (by rw [hop]; rfl)
    exact ⟨hpc,canonical (List.all_eq_true.mp spins pc hpc)⟩
  · push Not at h
    exact absurd rfl (fires_notWait (eventTmpl_notWait h) hf l q ok acq sc)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # Guarded synchronization

The decoded program has no releasing store, no atomic and no thread fence (static scans, evaluated
once), and every poll spins (`poll_site`); so synchronization is guarded where no mbarrier record
faults (`guardedOfNoObjectFault`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true := by
  decide +kernel

/-- No write releases. -/
theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- No event is an atomic. -/
theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

/-- No event is a thread fence. -/
theorem noThreadFence (hX : Consistent l kernel A m X) {i : EvId} {s : FenceSem}
    {scope : MbarScope} : ¬ X.ThreadFence i s scope :=
  noThreadFence_of_scan hX noThreadFenceCode

/-- **Fault-free object histories make synchronization guarded.** -/
theorem guardedOfNoObjectFault (hX : Consistent l kernel A m X)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded l kernel X :=
  guarded_of_scans hX noReleaseCode noAtomicCode noThreadFenceCode
    (fun _ _ _ _ _ _ he => (poll_site hX he).2) hf

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # No strong operation

Every memory instruction of the decoded program is weak (a static scan, evaluated once), the
program has no atomic, no tensor store and no bulk copy: no operation is strong at any scope, so
the strong pairs that `Race` exempts are ordered vacuously. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

variable {l : Launch} {m : Mem0} {X : Execution}

private theorem noStrongCode : kernel.code.all (fun ins => !strongOp ins.op) = true := by
  decide +kernel

/-- No thread access is strong. -/
theorem noStrongAccess (hX : Consistent l kernel Assumptions.all m X) {i : EvId} {a : Acc}
    {w : Bool} (h : X.Access i a w) : ¬ a.Strong := by
  have hop : ∀ ins ∈ kernel.code, strongOp ins.op = false := fun _ hm => by
    simpa using List.all_eq_true.mp noStrongCode _ hm
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, ⟨pc, he⟩⟩
  · rcases get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact fires_read_weak hf (hop _ (List.mem_of_getElem? hc))
  · rcases get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact fires_write_weak hf (hop _ (List.mem_of_getElem? hc))
  · exact (noAtomicEvent hX he).elim

/-- No operation is strong at any scope. -/
theorem not_strongScoped (hX : Consistent l kernel Assumptions.all m X) (r : AsyncCopy.Ref)
    (a : Acc) (g : Nat) : ¬ StrongScoped l X r a g := by
  intro h
  unfold StrongScoped at h
  split at h
  · obtain ⟨⟨w, hw⟩, hs, -⟩ := h
    exact noStrongAccess hX hw hs
  all_goals first
    | (obtain ⟨⟨addr, s, op, ⟨pc, hi⟩, hr⟩, -⟩ := h; exact no_tensorStore hX hi)
    | (obtain ⟨s, -, -, ⟨pc, hc⟩, -⟩ := h; exact no_copy hX hc)
    | (obtain ⟨s, -, ⟨pc, hc⟩, -⟩ := h; exact no_copy hX hc)
    | exact h

/-- **The strong pairs are ordered**: there are none. -/
theorem strongOrdered (hX : Consistent l kernel Assumptions.all m X) : StrongOrdered l X :=
  fun e _ a _ _ _ _ _ ⟨h1, _⟩ => (not_strongScoped hX e a _ h1).elim

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- The retry branches are a single negated, uniform branch back to the poll. -/
theorem poll_branch {L g pc r target F} (pick : Bool)
    (hc : kernel.code[pc]? = some ⟨some (r,true),.bra target true⟩)
    (hs : Assumptions.emuSites.contains pc = false) :
    SegU kernel Assumptions.all L g pc ((r,.pred pick)::F) (if pick then pc+1 else target) F := by
  intro t ht
  obtain ⟨pc0,sub,acc,fault,hp,tail⟩ := ht
  obtain ⟨u,h,hu⟩ := run_braNot hc pick ⟨pc0,sub,acc,fault,tail⟩ hp (Lib.bra_rule t) (segFree hs)
  exact .inl ⟨u,run_rtg h,hu⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- A poll also precedes a peer's later shuffle when the peer resumed using
the polling lane's exit as its mask witness. -/
public theorem meet_poll_shfl {L K A m X g h k k' pc l p ok a sc}
    (hX : Consistent L K A m X) (hw : SameWarp L g h)
    (he : X.get (g,k)=some ⟨pc,.wait l p ok a sc⟩)
    (lt : ((X.tr g).take k).countP Execution.isShfl < ((X.tr h).take k').countP Execution.isShfl)
    (len : k'<(X.tr h).length) : PollBefore L K X (g,k) (h,k') := by
  let c := ((X.tr g).take k).countP Execution.isShfl
  have count := countP_take_mono Execution.isShfl (X.tr h) (Nat.le_of_lt len)
  rw [List.take_length] at count
  obtain ⟨b,hb⟩ := Step.exists_shflK (X := X)
    (show c+1 ≤ (X.tr h).countP Execution.isShfl by dsimp [c]; omega)
  obtain ⟨⟨pb,md,x,y,z,r,o,get⟩,nb⟩ := id hb
  have later : b<k' := pos_before nb lt
  have ready : Ready L X (h,b) := hX.dependency.ready _ (by simp [Returned,get,Kind.resume])
  have lane : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have need := maskNeeds_mem L shflClass X (h,b) get rfl lane
    (Nat.testBit_two_pow_sub_one 32 _ ▸ decide_eq_true lane)
  have need' : Need.node (fun t => ∃ j, t = .thread (warpLane L h (laneOf L g),j) ∧
      MaskWait L shflClass X (warpLane L h (laneOf L g),j) (h,b)) ∈ Needs L X (h,b) := by
    simpa only [Needs,get,KindNeeds] using need
  obtain ⟨_,present,j,rfl,mask⟩ := ready _ need'
  have wl := Step.warpLane_of_sameWarp (sameWarp_symm hw)
  have mask' := wl ▸ mask
  obtain ⟨_,m',n',_,atb,hj⟩ := mask'
  obtain ⟨rfl,hb'⟩ := (maskK_shflClass _ _ _ _).mp atb.1
  have eq := hb'.2.symm.trans nb
  change n'=c at eq
  subst n'
  have after : k<j := by
    rcases hj with sh | ⟨_,ex⟩
    · have hs := ((maskK_shflClass _ _ _ _).mp sh.1).2
      obtain ⟨⟨_,_,_,_,_,_,_,sg⟩,nu⟩ := hs
      exact count_after he rfl nu ⟨_,sg,rfl⟩
    · obtain ⟨p',ge,_⟩ := (maskExitK_shflClass _ _ _ _).mp ex
      have last := Execution.exit_last hX hw.1.1 ge
      have seen := (List.getElem?_eq_some_iff.mp he).1
      change k < (X.tr g).length at seen
      change j+1 = (X.tr g).length at last
      have ne : k≠j := by rintro rfl; rw [he] at ge; cases ge
      omega
  have witness : Witness L X (.thread (g,j)) (h,b) :=
    Witness.of_need L need' (wl ▸ present) ⟨j,by rw [wl],mask⟩
  exact ⟨j,after,.tail (.single (.inl (DepStep.of_witness L witness)))
    (.inl (DepStep.of_resumes L (Resumes.of_blocking get rfl ⟨rfl,later,len⟩)))⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Sched

variable {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0}
  {X : Execution} {g pc q : Nat} {l : Loc} {sc : MbarScope}

private theorem wait_template {t : TState} {o : Option TState} {v : Tmpl}
    (hf : Fires t.pc v ⟨pc, .wait l q false true sc⟩ o) :
    ∃ k, t.pc = pc ∧ v = .wait l q k true sc := by
  cases v <;> simp_all [Fires]

/-- A witnessed next poll fixes its instruction, object, scope and parity for both
local outcomes, even when the witnessing execution changed other lanes. -/
public theorem next_poll_blocked {M : Timed K A L} (he : NextEv L K A m X g
    ⟨pc, .wait l q false true sc⟩) (hb : WaitBlk M X g l q) : PollBlocked M X g := by
  refine ⟨l, pc, q, ?_, hb⟩
  intro t ht ok
  obtain ⟨Y, hY, hpre, hget⟩ := he
  obtain ⟨o, hrun⟩ := hY.thr g (Frame.lt_of_get hY hget)
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hget
  have hs := List.take_append_drop (X.tr g).length (Y.tr g)
  rw [hpre, List.drop_eq_getElem_cons hlt, hv] at hs
  rw [← hs] at hrun
  have htail := ht.after_returned_prefix hrun
  generalize (Y.tr g).drop ((X.tr g).length + 1) = rest at htail
  cases htail with
  | step hl ef _ =>
    obtain ⟨v, hout, hf⟩ := ef
    obtain ⟨k, hpc, rfl⟩ := wait_template hf
    exact ⟨_, k ok, sc, hl, _, hout, ok, by rw [hpc], rfl⟩
  | last hl ef =>
    obtain ⟨v, _, hf⟩ := ef
    obtain ⟨k, _, rfl⟩ := wait_template hf
    obtain ⟨_, _, h⟩ := hf
    cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- A bounded ordinal assigned injectively to each actual issue bounds the trace count. -/
theorem count_le_tags {α : Type} {es : List α} {p : α → Bool} {n : Nat} (tag : Nat → Nat)
    (bound : ∀ {k e}, es[k]?=some e → p e → tag k<n)
    (one : ∀ {k j e f}, es[k]?=some e → p e → es[j]?=some f → p f → tag k=tag j → k=j) :
    es.countP p≤n := by
  classical
  let ids := (Finset.range es.length).filter (fun k => es[k]?.any p = true)
  have present {k} (h : k∈ids) : ∃ e, es[k]?=some e ∧ p e := by
    have hit := (Finset.mem_filter.mp h).2
    cases get : es[k]? with
    | none => rw [get] at hit; cases hit
    | some e => exact ⟨e,rfl,by simpa only [get,Option.any_some] using hit⟩
  have size : ids.card≤(Finset.range n).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro k h
      obtain ⟨_,get,hit⟩ := present h
      exact Finset.mem_range.mpr (bound get hit)
    · intro k a j b eq
      obtain ⟨_,get,hit⟩ := present a
      obtain ⟨_,other,use⟩ := present b
      exact one get hit other use eq
  dsimp only [ids] at size
  rwa [←MbarRing.Slot.countP_take_card,List.take_length,Finset.card_range] at size

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The rendezvous schedule of a worker lane

A worker thread (warps 4 to 7) meets the CTA barriers at the two startup syncs (12, 14), the
dispatch round's publication sync (2338), the two syncs of its role (idle warps 4 and 5: 2334 and
2335; the loader, warp 6: the begin and end of its loop; the mma warp, 7: its two), the second
dispatch round's sync (2338) and the final sync (2853). `workerBar w t` is the pc of the `t`-th. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The two rendezvous of the role of warp `w`. -/
@[expose] def workerMid (w : Nat) : List Nat :=
  if w < 6 then [2334, 2335] else if w = 6 then [2346, 2419] else [2424, 2554]

@[expose]
def workerBar (w t : Nat) : Nat := ([12, 14, 2338] ++ workerMid w ++ [2338, 2853]).getD t 0

theorem workerBar_fixed (w : Nat) : workerBar w 0 = 12 ∧ workerBar w 1 = 14 ∧
    workerBar w 2 = 2338 ∧ workerBar w 5 = 2338 ∧ workerBar w 6 = 2853 := by
  unfold workerBar workerMid
  split
  · simp
  · split <;> simp

theorem workerBar_idle {w : Nat} (h : w < 6) :
    workerBar w 3 = 2334 ∧ workerBar w 4 = 2335 := by
  simp [workerBar, workerMid, h]

theorem workerBar_loader : workerBar 6 3 = 2346 ∧ workerBar 6 4 = 2419 := by
  simp [workerBar, workerMid]

theorem workerBar_mma : workerBar 7 3 = 2424 ∧ workerBar 7 4 = 2554 := by
  simp [workerBar, workerMid]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
