-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.Tmem.AccessCp
import Lemmas.Tcgen05.TcDataCell
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Kernels.InklingRelDecode.Proof.Prologue.Export.RegBand
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
public import Lemmas.Protocol.UnitObject
public import Lemmas.Protocol.UnitNotify
import Lemmas.Protocol.ObjectSource
import Lemmas.Tcgen05.TcMmaZeroMask
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Domain.Trace
public import Lemmas.Protocol.SingleTmaRing.Order
import Lemmas.Tcgen05.MmaObservedReads
public import Lemmas.Protocol.NotifyBlocker
public import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Lemmas.MBarrier.MBarrierInitOrder
import Lemmas.V5.Cert.StaticTc
public import Lemmas.Tcgen05.TmemWriters
public import Lemmas.Tcgen05.TcFence
public import Lemmas.Protocol.SingleTmaRing.Faults
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.PairTmaRing.Blocker
public import Lemmas.Protocol.SingleTmaRing.RingFacts
import Lemmas.Protocol.SingleTmaRing.Ordered
import Lemmas.Tensor.BoxInj
public import Lemmas.Protocol.RegionByte
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Lemmas.Order.Order
public import Lemmas.Order.ElectOrdinal
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Mathlib.Tactic.IntervalCases
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn

/-! ## Protocol.Mbar.Scalar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX MbarRow RowCert


@[expose] def Object.offset : Object → Nat
  | .score s => Iface.sReady s | .prob s => Iface.pReady s | .done => Iface.oDone

@[expose] def Object.loc (o : Object) (L : Launch) (c : Nat) : Loc :=
  ⟨.shared,c,L.sharedBase+o.offset⟩

private theorem same {L c g o z} (eq : Object.loc o L c=MbarRow.loc L g z.offset) :
    o=z ∧ g/L.block=c := by
  obtain ⟨_,cta,off⟩ := Loc.mk.inj eq
  have h := Nat.add_left_cancel off
  refine ⟨?_,cta.symm⟩
  cases o <;> cases z <;> simp only [Object.offset,Iface.sReady,Iface.pReady,Iface.oDone] at h
  all_goals first | rfl | (congr 1; apply Fin.ext; omega) | omega

private theorem outside {L c g o n} (out : n<213280 ∨ 213312<n)
    (eq : Object.loc o L c=MbarRow.loc L g n) : False := by
  have off := Nat.add_left_cancel (Loc.mk.inj eq).2.2
  cases o <;> simp only [Object.offset,Iface.sReady,Iface.pReady,Iface.oDone] at off <;> omega

/-- Each scalar object has one producer instruction and one polling instruction.
The score and probability slots alternate on successive blocks. -/
inductive Use (L : Launch) (X : Execution) (g k : Nat) (e : Event) (c : Nat) :
    Object → Prop where
  | init {o} (kind : e.kind=.mbInit (o.loc L c) 1) : Use L X g k e c o
  | scoreWait (pc : e.pc=1257) (dataLane : g%L.block/32<4)
      (kind : Wait e ((Object.score (slot2 (roundAt X g k 1257))).loc L c)
        (roundAt X g k 1257/2%2)) : Use L X g k e c (.score (slot2 (roundAt X g k 1257)))
  | scoreCommit (pc : e.pc=2499) (warp : g%L.block/32=7)
      (kind : Commit e ((Object.score (slot2 (roundAt X g k 2462-1))).loc L c)) :
      Use L X g k e c (.score (slot2 (roundAt X g k 2462-1)))
  | probWait (pc : e.pc=2510) (warp : g%L.block/32=7)
      (kind : Wait e ((Object.prob (slot2 (roundAt X g k 2510))).loc L c)
        (roundAt X g k 2510/2%2)) : Use L X g k e c (.prob (slot2 (roundAt X g k 2510)))
  | probArrive (pc : e.pc=1013) (lead : g%L.block=0)
      (kind : Arrive e ((Object.prob (slot2 (((X.tr g).take k).countP (·.pc==1013)))).loc L c) 0) :
      Use L X g k e c (.prob (slot2 (((X.tr g).take k).countP (·.pc==1013))))
  | doneWait (pc : e.pc=2239) (dataLane : g%L.block/32<4)
      (kind : Wait e (Object.done.loc L c) (roundAt X g k 2239%2)) : Use L X g k e c .done
  | doneCommit (pc : e.pc=2548) (warp : g%L.block/32=7)
      (kind : Commit e (Object.done.loc L c)) : Use L X g k e c .done

theorem uses {Q L X g k e c o} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some e) (hm : RowCert.MbarOf e (Object.loc o L c)) :
    g/L.block=c ∧ Use L X g k e c o := by
  cases mbar_use rows hg he hm with
  | startup _ h | dispatch _ h => cases h
  | prologue _ h =>
    cases h with
    | init _ _ addr kd _ _ _ _ _ => exact ⟨(Loc.mk.inj addr).2.1.symm,.init kd⟩
    | preloadArrive _ _ addr _ | preloadCopy _ _ addr _ =>
      exact (outside (.inl (by unfold Iface.kvReady; omega)) addr).elim
  | epilogue _ h =>
    cases h with | finalWait _ addr _ => exact (outside (.inr (by decide)) addr).elim
  | loader _ h =>
    cases h with
    | emptyWait _ addr _ => exact (outside (.inl (by unfold Iface.kvEmpty; omega)) addr).elim
    | readyArrive _ _ addr _ | readyCopy _ _ addr _ =>
      exact (outside (.inl (by unfold Iface.kvReady; omega)) addr).elim
  | softmax hw h =>
    cases h with
    | pArrive pc lead addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .prob _) addr
      exact ⟨cta,.probArrive pc lead kd⟩
    | sWait pc addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .score _) addr
      exact ⟨cta,.scoreWait pc hw.1 kd⟩
    | oWait pc addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .done) addr
      exact ⟨cta,.doneWait pc hw.1 kd⟩
  | mma hw h =>
    cases h with
    | readyWait _ addr _ => exact (outside (.inl (by unfold Iface.kvReady; omega)) addr).elim
    | emptyCommit _ addr _ => exact (outside (.inl (by unfold Iface.kvEmpty; omega)) addr).elim
    | finalCommit _ addr _ => exact (outside (.inr (by decide)) addr).elim
    | pWait pc addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .prob _) addr
      exact ⟨cta,.probWait pc hw.1 kd⟩
    | sCommit pc addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .score _) addr
      exact ⟨cta,.scoreCommit pc hw.1 kd⟩
    | doneCommit pc addr kd =>
      obtain ⟨rfl,cta⟩ := same (z := .done) addr
      exact ⟨cta,.doneCommit pc hw.1 kd⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Mbar.ScalarPoll -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX MbarRow
open PTX.V5 (okPolls)

@[expose] def Object.pc : Object → Nat | .score _ => 1257 | .prob _ => 2510 | .done => 2239
@[expose] def Object.index : Object → Nat | .score s | .prob s => s.val | .done => 0
@[expose] def Object.width : Object → Nat | .score _ | .prob _ => 2 | .done => 1
@[expose] def Object.visits (o : Object) (n : Nat) := (n+o.width-1-o.index)/o.width

@[expose] def Object.atRound : Object → Nat → Object
  | .score _, n => .score (slot2 n) | .prob _, n => .prob (slot2 n) | .done, _ => .done

private theorem visit_step (o : Object) (n : Nat) :
    o.visits (n+1) = o.visits n + if o=o.atRound n then 1 else 0 := by
  cases o <;> simp only [Object.visits,Object.atRound,Object.width,Object.index]
  all_goals simp
  all_goals split <;> rename_i eq
  all_goals first | (apply_fun Fin.val at eq; change _=n%2 at eq; omega) |
    (have ne : _≠n%2 := fun h => eq (Fin.ext h); omega)

theorem wait_obj {Q L X g k c o pc q ok a sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨pc,.wait (Object.loc o L c) q ok a sc⟩) :
    g/L.block=c ∧ pc=o.pc ∧ o=o.atRound (roundAt X g k pc) ∧
      q=roundAt X g k pc/o.width%2 := by
  obtain ⟨cta,use⟩ := uses rows hg he rfl
  refine ⟨cta,?_⟩
  generalize h : (Event.mk pc (.wait (Object.loc o L c) q ok a sc))=e at use
  cases use with
  | init kind => cases h; cases kind
  | scoreCommit _ _ kind | doneCommit _ _ kind => cases h; obtain ⟨_,kd,_⟩ := kind; cases kd
  | probArrive _ _ kind => cases h; cases kind
  | scoreWait pos _ kind | probWait pos _ kind | doneWait pos _ kind =>
    cases h
    obtain ⟨_,hk⟩ := kind
    cases pos
    obtain ⟨_,rfl,_⟩ := Kind.wait.inj hk
    exact ⟨rfl,rfl,by simp [Object.width]⟩

theorem wait_pc {Q L X g k l q ok a sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (o : Object) (he : X.get (g,k)=some ⟨o.pc,.wait l q ok a sc⟩) :
    l=(o.atRound (roundAt X g k o.pc)).loc L (g/L.block) := by
  cases mbar_use rows hg he (l := l) rfl with
  | startup _ h | dispatch _ h => cases h
  | prologue _ h =>
    cases h with
    | init _ _ _ h _ _ _ _ _ | preloadArrive _ _ _ h => cases h
    | preloadCopy _ _ _ h => obtain ⟨_,_,h,_⟩ := h; cases h
  | epilogue _ h =>
    cases h with | finalWait pos _ _ => cases o <;> cases pos
  | loader _ h =>
    cases h with
    | emptyWait pos _ _ => cases o <;> cases pos
    | readyArrive _ _ _ h => cases h
    | readyCopy _ _ _ h => obtain ⟨_,_,h,_⟩ := h; cases h
  | softmax _ h =>
    cases h with
    | sWait pos addr _ | oWait pos addr _ => cases o <;> first | exact addr | cases pos
    | pArrive _ _ _ h => cases h
  | mma _ h =>
    cases h with
    | readyWait pos _ _ => cases o <;> cases pos
    | pWait pos addr _ => cases o <;> first | exact addr | cases pos
    | sCommit _ _ h | doneCommit _ _ h | emptyCommit _ _ h | finalCommit _ _ h =>
      obtain ⟨_,kd,_⟩ := h; cases kd

theorem count {Q L X g} (rows : MbarRows Q L X) (hg : g<L.threads) (o : Object) (k : Nat) :
    V5.okPolls (o.loc L (g/L.block)) ((X.tr g).take k)=o.visits (roundAt X g k o.pc) := by
  apply Lib.PollEvent.count_index (fun n => decide (o=o.atRound n)) o.visits
  · cases o <;> simp [Object.visits,Object.width,Object.index]
  · intro n; simpa using visit_step o n
  · intro j e get
    constructor
    · intro hit
      obtain ⟨p,q,ac,sc,rfl⟩ := Lib.PollEvent.obj_iff.mp hit
      obtain ⟨_,rfl,slot,_⟩ := wait_obj rows hg get
      exact ⟨Lib.PollEvent.at_iff.mpr ⟨_,_,_,_,rfl⟩,decide_eq_true slot⟩
    · rintro ⟨hit,slot⟩
      obtain ⟨l,q,ac,sc,rfl⟩ := Lib.PollEvent.at_iff.mp hit
      have addr := wait_pc rows hg o get
      change decide (o=o.atRound (roundAt X g j o.pc))=true at slot
      rw [←of_decide_eq_true slot] at addr
      exact Lib.PollEvent.obj_iff.mpr ⟨_,_,_,_,by rw [addr]⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Tmem.DataStatic -/

section

/-! # What a `tcgen05.ld` or `tcgen05.st` event shows

The kernel's loads and stores are the `16x32bx2` forms of the four sites: the softmax warps load
the score buffer of the round's parity (pc 1265), store the probabilities (pc 1009), load and store
the accumulator (pc 2260, 2328), and the epilogue loads it (pc 2607). The address is the buffer's
column plus the lane field `k 2^21` of the warp's broadcast word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

/-- **The shape of a load event.** -/
public theorem ld_static (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) {pc a vals sh}
    (he : X.get (g,j) = some ⟨pc,.tc (.ld a vals sh)⟩) :
    ∃ i k, k < 4 ∧ ((pc = 1265 ∧ a = i%2*128 + k*2^21) ∨
        ((pc = 2260 ∨ pc = 2607) ∧ a = 256 + k*2^21)) ∧ sh = .s16x32bx2 64 ∧ vals.length = 64 := by
  obtain ⟨i,w,-,-,eq⟩ := Export.tc_operand hp hX hf base he (by rfl)
  simp only [tcStatic] at eq
  unfold Lib.opStatic Lib.bcastOffset at eq
  refine ⟨i,(Lib.word w).toNat % 4,Nat.mod_lt _ (by norm_num),?_⟩
  split_ifs at eq
  all_goals obtain ⟨rfl,-,rfl⟩ := TcKind.ld.inj eq
  · have hpc : pc = 1265 := by omega
    subst pc
    exact ⟨.inl ⟨rfl,rfl⟩,rfl,Lib.load_count_at hX he (by simp)⟩
  · have hpc : pc = 2260 := by omega
    subst pc
    exact ⟨.inr ⟨.inl rfl,rfl⟩,rfl,Lib.load_count_at hX he (by simp)⟩
  · have hpc : pc = 2607 := by omega
    subst pc
    exact ⟨.inr ⟨.inr rfl,rfl⟩,rfl,Lib.load_count_at hX he (by simp)⟩

/-- **The shape of a store event.** -/
public theorem st_static (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) {pc a vals sh}
    (he : X.get (g,j) = some ⟨pc,.tc (.st a vals sh)⟩) :
    ∃ i k, k < 4 ∧ ((pc = 2328 ∧ a = 256 + k*2^21 ∧ sh = .s16x32bx2 64 ∧ vals.length = 64) ∨
      (pc = 1009 ∧ a = i%2*128 + k*2^21 ∧ sh = .s16x32bx2 32 ∧ vals.length = 32)) := by
  obtain ⟨i,w,-,-,eq⟩ := Export.tc_operand hp hX hf base he (by rfl)
  simp only [tcStatic] at eq
  unfold Lib.opStatic Lib.bcastOffset at eq
  refine ⟨i,(Lib.word w).toNat % 4,Nat.mod_lt _ (by norm_num),?_⟩
  split_ifs at eq
  all_goals obtain ⟨rfl,-,rfl⟩ := TcKind.st.inj eq
  · have hpc : pc = 2328 := by omega
    subst pc
    exact .inl ⟨rfl,rfl,rfl,Lib.store_count_2328 hX he⟩
  · have hpc : pc = 1009 := by omega
    subst pc
    exact .inr ⟨rfl,rfl,rfl,Lib.store_count_1009 hX he⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Tmem.WriteStore -/

section

/-! # The cells of the kernel's `tcgen05.st` stores

The two stores of the softmax warps are `16x32bx2`: the store of the probabilities (pc 1009, 32
registers at the score buffer `ba` of the round, `ba` zero or 128) and the rescale store of the
accumulator (pc 2328, 64 registers at column 256). The cell of register `j` of thread `g` is in
the thread's CTA, in the lane `32 (warp % 4) + lane % 16` and in the column
`ba + (0 or the split) + j`: the cell fixes the thread among the data lanes of its CTA. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.Proof PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The cell of a half-split `16x32bx2` access** at `ba + w 2^21` (the base and the split below
the column field). -/
public theorem cell_split (L : Launch) (g ba off w j : Nat) (hba : ba + off < 2 ^ 16) :
    tcDataCell L g (.s16x32bx2 off) (ba + w * 2 ^ 21) j =
      ⟨g / L.block, g % L.block / 32 % 4 * 32 + laneOf L g % 16,
        ba + (if laneOf L g < 16 then 0 else off) + j⟩ := by
  unfold tcDataCell TcShape.base TcShape.columnIn TcShape.laneIn TcShape.lanes chunkOffset laneBase
  by_cases hl : laneOf L g < 16
  · simp only [hl, ↓reduceIte]
    have e1 : (ba + w * 2 ^ 21) / 2 ^ 16 = w * 32 := by omega
    have e2 : (ba + w * 2 ^ 21) % 2 ^ 16 = ba := by omega
    rw [e1, e2]
    have e3 : w * 32 % 32 = 0 := by omega
    have e4 : laneOf L g % 16 = laneOf L g := by omega
    simp only [e3, e4]
    congr 1
  · simp only [hl, ↓reduceIte]
    have e1 : (ba + w * 2 ^ 21 + off) / 2 ^ 16 = w * 32 := by omega
    have e2 : (ba + w * 2 ^ 21 + off) % 2 ^ 16 = ba + off := by omega
    rw [e1, e2]
    have e3 : w * 32 % 32 = 0 := by omega
    simp only [e3]
    congr 1

/-- **Two data lanes of one CTA whose half-split stores share a cell are one thread.** -/
public theorem split_thread {L : Launch} {g h ba off w w' j j' : Nat} (hba : ba + off < 2 ^ 16)
    (hj : j < off) (hj' : j' < off) (hg : g % L.block < 128) (hh : h % L.block < 128)
    (hc : g / L.block = h / L.block)
    (heq : tcDataCell L g (.s16x32bx2 off) (ba + w * 2 ^ 21) j =
      tcDataCell L h (.s16x32bx2 off) (ba + w' * 2 ^ 21) j') : g = h := by
  rw [cell_split L g ba off w j hba, cell_split L h ba off w' j' hba] at heq
  simp only [TcMma.Cell.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  unfold laneOf at h2 h3
  have : g % L.block = h % L.block := by
    split_ifs at h3 <;> omega
  have hdiv := Nat.div_add_mod g L.block
  have hdiv' := Nat.div_add_mod h L.block
  rw [← hdiv, ← hdiv', hc, this]

/-- **A cell of the kernel's stores**: the store is a data lane's, one of the two sites, and the
cell is the half-split cell of its register. -/
public theorem st_write_cell {x : EvId} {cell : Cell} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) (h : StoreCell L X x cell) :
    x.1 % L.block < 128 ∧ x.1 < L.threads ∧
      ((∃ a vals ba w j, X.get x = some ⟨1009, .tc (.st a vals (.s16x32bx2 32))⟩ ∧
        a = ba + w * 2 ^ 21 ∧ (ba = 0 ∨ ba = 128) ∧ j < 32 ∧
        cell = tcDataCell L x.1 (.s16x32bx2 32) a j) ∨
      ∃ a vals w j, X.get x = some ⟨2328, .tc (.st a vals (.s16x32bx2 64))⟩ ∧
        a = 256 + w * 2 ^ 21 ∧ j < 64 ∧ cell = tcDataCell L x.1 (.s16x32bx2 64) a j) := by
  obtain ⟨g,k⟩ := x
  obtain ⟨a,vals,sh,j,⟨pc,he⟩,hj,hc⟩ := h
  have ly := Export.tc_data_lane hp hX hf he (by rfl)
  refine ⟨ly,V5.Frame.lt_of_get hX he,?_⟩
  obtain ⟨i,w,-,hpc⟩ := st_static hp hX hf base he
  rcases hpc with ⟨rfl,ha,rfl,hl⟩ | ⟨rfl,ha,rfl,hl⟩
  · exact .inr ⟨a,vals,w,j,he,ha,by omega,hc⟩
  · refine .inl ⟨a,vals,i%2*128,w,j,he,by omega,by omega,by omega,hc⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Mbar.ScalarTime -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.V5.Progress MbarRow
open PTX.V5 (okPolls)

@[expose] def Object.waitSlot (o : Object) (r : Nat) :=
  match o with
  | .score _ => Lib.Slots.scoreWait r | .prob _ => Lib.Slots.probWait r
  | .done => Lib.Slots.doneWait (r+1)

@[expose] def Object.blockOf (o : Object) (j : Nat) := o.index + o.width*j

theorem Object.block_mono (o : Object) : Monotone o.blockOf := by
  intro a b ab
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ab) _

theorem Object.wait_mono (o : Object) : Monotone o.waitSlot := by
  intro a b ab
  cases o
  · change 1000+400*a+200+64≤1000+400*b+200+64; omega
  · change 1000+400*(a+1)+100+15≤1000+400*(b+1)+100+15; omega
  · change 1000+400*(a+1)+200+70≤1000+400*(b+1)+200+70; omega

theorem Object.at_block (o : Object) (j : Nat) : o=o.atRound (o.blockOf j) := by
  cases o <;> simp only [Object.atRound,Object.blockOf,Object.width,Object.index] <;>
    (congr 1; apply Fin.ext; dsimp [slot2]; omega)

theorem Object.block_visits {o : Object} {r : Nat} (eq : o=o.atRound r) :
    o.blockOf (o.visits r)=r ∧ o.visits r=r/o.width := by
  cases o <;> simp only [Object.atRound,Object.visits,Object.width,Object.index,Object.blockOf] at *
  all_goals first | omega | (
    injection eq with same
    have pos := congrArg Fin.val same
    change _=r%2 at pos; omega)

theorem Object.last_block {o : Object} {N j : Nat} : j<o.visits N ↔ o.blockOf j<N := by
  cases o <;> simp only [Object.visits,Object.width,Object.index,Object.blockOf] <;> omega

@[expose] def Waiting (L : Launch) (m : Mem0) (X : Execution) (o : Object) (c g : Nat) :=
  ∃ q sc, NextEv L kernel Assumptions.all m X g ⟨o.pc,.wait (o.loc L c) q false true sc⟩

theorem wait_clock {Q L m X c g o} (hp : Pre Q L m) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (wait : Waiting L m X o c g) :
    let j := V5.okPolls (o.loc L c) (X.tr g)
    j<o.visits (Lib.blocksOf Q L c) ∧ o.waitSlot (o.blockOf j)=threadTime (scheduleV Q L) X g := by
  obtain ⟨q,sc,hn⟩ := wait
  have hg := hn.lt
  obtain ⟨Y,hY,pref,get⟩ := id hn
  obtain ⟨cta,_,pos,_⟩ := wait_obj (rows Y hY) hg get
  have ord := count (rows Y hY) hg o (X.tr g).length
  simp only [roundAt,pref,cta] at pos ord
  have block := (Object.block_visits pos).1
  rw [←ord] at block
  dsimp only
  rw [Object.last_block,block,←cta]
  cases o with
  | score s =>
    exact ⟨Softmax.Export.wait_bound hp hf hn (.inl rfl),
      (Softmax.Export.wait_time hp hf hn (.inl rfl)).symm⟩
  | prob s =>
    obtain ⟨bound,clock⟩ := Mma.Export.wait_time hp hf hn (.inr rfl)
    exact ⟨bound,clock.symm⟩
  | done =>
    have bound := Softmax.Export.wait_bound hp hf hn (.inr rfl)
    change V5.pollRound 2239 (X.tr g)+1<_ at bound
    exact ⟨Nat.lt_of_succ_lt bound,(Softmax.Export.wait_time hp hf hn (.inr rfl)).symm⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Shared.KvPreSame -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof

private theorem half_of_warp {w : Nat} (small : w<2) :
    (Lib.word (b32 w)).toNat%2=w%2 := by
  have : w=0 ∨ w=1 := by omega
  rcases this with rfl|rfl <;> decide

/-- **Two prologue preload copies of one CTA that write one byte are one event.** The box of a
copy is fixed by its site and the parity of its warp (the broadcast of the warp index), the
elected lane of a warp is unique, and a site is visited once. -/
theorem preload_same_use {Q L m X g1 k1 pc1 a1 sp1 g2 k2 pc2 a2 sp2 x1 y1 z1 x2 y2 z2 l}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X)
    (e1 : X.get (g1,k1)=some ⟨pc1,.tensorIssue a1 sp1⟩)
    (e2 : X.get (g2,k2)=some ⟨pc2,.tensorIssue a2 sp2⟩)
    (s1 : pc1∈Iface.preloadSites) (s2 : pc2∈Iface.preloadSites)
    (cta : g1/L.block=g2/L.block)
    (w1 : TensorCopy.writeLoc sp1 x1 y1 z1=some l)
    (w2 : TensorCopy.writeLoc sp2 x2 y2 z2=some l) : g1=g2 ∧ k1=k2 := by
  have range (pc : Nat) (s : pc∈Iface.preloadSites) : 27≤pc ∧ pc<574 := by
    simp only [Iface.preloadSites,List.mem_cons,List.not_mem_nil,or_false] at s
    omega
  obtain ⟨σ1,bar1,-⟩ := Prologue.Export.preload_dest hp hX e1 s1
  obtain ⟨σ2,bar2,-⟩ := Prologue.Export.preload_dest hp hX e2 s2
  obtain ⟨-,-,warp1,elected1,-⟩ := rows.prologue.1.copy (range pc1 s1).1 (range pc1 s1).2 e1 bar1
  obtain ⟨-,-,warp2,elected2,-⟩ := rows.prologue.1.copy (range pc2 s2).1 (range pc2 s2).2 e2 bar2
  obtain ⟨p1,a1',ok1,i1,r1,m1,get1,box1⟩ := Prologue.Export.preload_box hp hX e1 s1
  obtain ⟨p2,a2',ok2,i2,r2,m2,get2,box2⟩ := Prologue.Export.preload_box hp hX e2 s2
  have rv1 := Export.psh_recv hp hX hf get1 m1
  have rv2 := Export.psh_recv hp hX hf get2 m2
  rw [rv1,half_of_warp warp1] at box1
  rw [rv2,half_of_warp warp2] at box2
  obtain ⟨lo1,hi1⟩ := box1 w1
  obtain ⟨lo2,hi2⟩ := box2 w2
  have same := Iface.preloadOff_apart s1 s2 (by omega : (g1%L.block/32)%2<2)
    (by omega : (g2%L.block/32)%2<2) (by omega) (by omega)
  obtain ⟨hpc,hhalf⟩ := same
  have warp : g1%L.block/32=g2%L.block/32 := by omega
  have hg1 := V5.Frame.lt_of_get hX e1
  have hg2 := V5.Frame.lt_of_get hX e2
  obtain ⟨ev1,hev1,rest1⟩ := elected1
  obtain ⟨ev2,hev2,rest2⟩ := elected2
  have lead1 := Protocol.KV.leader_eq hX hg1 ⟨ev1,(List.take_sublist _ _).subset hev1,rest1⟩
  have lead2 := Protocol.KV.leader_eq hX hg2 ⟨ev2,(List.take_sublist _ _).subset hev2,rest2⟩
  rw [cta,warp] at lead1
  obtain rfl : g1=g2 := lead1.symm.trans lead2
  subst hpc
  refine ⟨rfl,?_⟩
  by_contra ne
  have fresh (k) (pc a sp) (e : X.get (g1,k)=some ⟨pc,.tensorIssue a sp⟩)
      (s : pc∈Iface.preloadSites) := Prologue.Export.preload_fresh hp hX hf e s
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have get : ((X.tr g1).take k2)[k1]?=some ⟨pc1,.tensorIssue a1 sp1⟩ := by
      rw [List.getElem?_take_of_lt lt]; exact e1
    have := fresh k2 pc1 a2 sp2 e2 s1
    have pos := (List.countP_pos_iff (p := fun e : Event => e.pc==pc1)).mpr
      ⟨_,List.mem_of_getElem? get,
      (by show (pc1==pc1)=true; exact beq_self_eq_true _)⟩
    omega
  · have get : ((X.tr g1).take k1)[k2]?=some ⟨pc1,.tensorIssue a2 sp2⟩ := by
      rw [List.getElem?_take_of_lt lt]; exact e2
    have := fresh k1 pc1 a1 sp1 e1 s1
    have pos := (List.countP_pos_iff (p := fun e : Event => e.pc==pc1)).mpr
      ⟨_,List.mem_of_getElem? get,
      (by show (pc1==pc1)=true; exact beq_self_eq_true _)⟩
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Mbar.ScalarHistory -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow RowCert

theorem parity {Q L X o c g k pc q ok ac sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (get : X.get (g,k)=some ⟨pc,.wait (Object.loc o L c) q ok ac sc⟩) :
    q=V5.okPolls (o.loc L c) ((X.tr g).take k)%2 := by
  obtain ⟨rfl,rfl,slot,par⟩ := wait_obj rows hg get
  rw [count rows hg o k,(Object.block_visits slot).2,par]

theorem prob_use {Q L X c s g k e} (rows : MbarRows Q L X) (hg : g<L.threads)
    (get : X.get (g,k)=some e) (hm : RowCert.MbarOf e ((Object.prob s).loc L c)) :
    let l := (Object.prob s).loc L c
    e.kind=.mbInit l 1 ∨ (∃ q, Wait e l q) ∨ (g=c*L.block ∧ Arrive e l 0) := by
  obtain ⟨cta,use⟩ := uses rows hg get hm
  cases use with
  | init hk => exact .inl hk
  | probWait _ _ wait => exact .inr (.inl ⟨_,wait⟩)
  | probArrive _ zero arr =>
    have addr := Nat.div_add_mod g L.block
    rw [cta,zero,Nat.add_zero,Nat.mul_comm] at addr
    exact .inr (.inr ⟨addr.symm,arr⟩)

/-- Lane zero's probability publication is the only unit arrival on this slot. -/
theorem probability {Q L m X c} (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (s : Fin 2) :
    Unit.Obj X ((Object.prob s).loc L c) 1 (fun _ => c*L.block) 0 := by
  have ho := hX.tma.2.2.1
  let l := (Object.prob s).loc L c
  refine ⟨by decide,fun _ _ _ => Subsingleton.elim ..,?_,Mbar.initFirst hX rows init _,
    AsyncCopy.objects_noInval ho (fun _ _ ⟨_,he⟩ => Lib.no_inval hX he) _,?_,by decide⟩
  · intro r hr
    cases AsyncCopy.record_source ho hr with
    | init _ _ ha => exact .init ha
    | wait hid he ha => exact .poll hid he ha
    | inval _ he _ => exact (Lib.no_inval hX he).elim
    | increment _ he _ | arriveOn _ he _ _ _ => exact (Lib.no_asyncArrive hX he).elim
    | bulk _ he _ _ => exact (Lib.no_copy hX he).elim
    | clc _ he _ _ _ => exact (Lib.no_clc hX he).elim
    | @tensor i _ _ _ _ he hm _ =>
      obtain ⟨g,k⟩ := i
      rcases prob_use rows (V5.Frame.lt_of_get hX he) he hm with kd|⟨_,_,kd⟩|⟨_,kd⟩ <;> cases kd
    | @commit i _ _ rank _ he ht _ =>
      obtain ⟨g,k⟩ := i
      rcases prob_use rows (V5.Frame.lt_of_get hX he) he ⟨rank,ht⟩ with kd|⟨_,_,kd⟩|⟨_,kd⟩ <;>
        cases kd
    | arrive hid he ha =>
      rcases prob_use rows (V5.Frame.lt_of_get hX he) he rfl with kd|⟨_,_,kd⟩|⟨owner,kd⟩
      · cases kd
      · cases kd
      · obtain ⟨_,rfl,rfl,rfl,rfl⟩ := Kind.arrive.inj kd
        exact .arrive hid ⟨0,owner⟩ he ha
  · intro g k pc q ac sc get
    rw [parity rows (V5.Frame.lt_of_get hX get) get]
    simp

private theorem notify_use {Q L X c o g k e} (rows : MbarRows Q L X) (hg : g<L.threads)
    (get : X.get (g,k)=some e) (hm : RowCert.MbarOf e (Object.loc o L c))
    (cm : (∃ s,o=.score s) ∨ o=.done) :
    let l := o.loc L c
    e.kind=.mbInit l 1 ∨ (∃ q, Wait e l q) ∨
      (g/L.block=c ∧ g%L.block/32=7 ∧ e.pc ∈ [2499,2548] ∧ Commit e l) := by
  obtain ⟨cta,use⟩ := uses rows hg get hm
  cases use with
  | init hk => exact .inl hk
  | scoreWait _ _ wait | doneWait _ _ wait => exact .inr (.inl ⟨_,wait⟩)
  | scoreCommit pc warp kd | doneCommit pc warp kd => exact .inr (.inr ⟨cta,warp,by simp [pc],kd⟩)
  | probArrive | probWait => rcases cm with ⟨s,h⟩|h <;> cases h

/-- Score and output-done updates are elected, single-CTA commit notifications. -/
theorem notification {Q L m X c o} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (cm : (∃ s,o=.score s) ∨ o=.done) :
    Notify.Obj X (Object.loc o L c) (KV.leader L X c 7) (o.loc L c) 0 := by
  refine Notify.Obj.of_commits hX (Mbar.initFirst hX rows init _) ?_ ?_
    (fun he _ => Lib.no_copy hX he) (fun he _ => Lib.no_asyncArrive hX he)
    (Lib.no_clc hX) (Lib.no_inval hX) ?_ ?_ (by decide)
  · intro g k pc tx n rel sc get
    rcases notify_use rows (V5.Frame.lt_of_get hX get) get rfl cm with kd|⟨_,_,kd⟩|⟨_,_,_,_,kd,_⟩
        <;>
      cases kd
  · rintro ⟨g,k⟩ pc a sp get obj
    rcases notify_use rows (V5.Frame.lt_of_get hX get) get obj cm with kd|⟨_,_,kd⟩|⟨_,_,_,_,kd,_⟩
        <;>
      cases kd
  · rintro ⟨g,k⟩ pc sp rank get ht
    have hg := V5.Frame.lt_of_get hX get
    rcases notify_use rows hg get ⟨rank,ht⟩ cm with kd|⟨_,_,kd⟩|⟨cta,warp,site,sp',kd,addr,_⟩
    · cases kd
    · cases kd
    obtain rfl := TcKind.commit.inj (Kind.tc.inj kd)
    obtain ⟨ev,mem,won⟩ := Mma.Export.elected hp hX hf get (fun _ => nofun)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at site ⊢; tauto)
    have lead := KV.leader_eq hX hg ⟨ev,(List.take_sublist k _).subset mem,won⟩
    rw [cta,warp] at lead
    exact ⟨lead.symm,addr⟩
  · intro g k pc q ac sc get
    rw [parity rows (V5.Frame.lt_of_get hX get) get]
    simp

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Tmem.MmaCells -/

section

/-! # The cells of the MMAs

A QK issue's result cells are the 128 columns of its score buffer, a PV issue's the 128 columns of
the accumulator at column 256, and the A cells of a PV issue the 8 columns of its slice of the
probabilities: every one in the issuing CTA, below column 512. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem writeCell_resultCell {s : OperandSpec} {base row col : Nat} {mask : List Nat}
    {cell : Cell} (h : writeCell s base mask row col = some cell) :
    resultCell s base row col = some cell := by
  unfold writeCell at h
  dsimp only at h
  split at h
  · cases h
  · simp only [bind, Option.bind] at h
    split at h
    · cases h
    · rename_i c hc
      dsimp only at h
      split at h
      · cases h
      · dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h
          rw [hc, h]
        · cases h

private theorem resultCell_cols {s : OperandSpec} {base row col : Nat} {cell : Cell}
    (hm : s.descriptor.m = 64) (hg : s.descriptor.group = .one) (hw : s.descriptor.ws = false)
    (hn : s.descriptor.n = 128) (h : resultCell s base row col = some cell) :
    cell.column = base % 2 ^ 16 + col ∧ col < 128 ∧ base % 2 ^ 16 + 128 ≤ 512 ∧
      (cell.cta = s.lowCta ∨ cell.cta = s.highCta) := by
  unfold resultCell at h
  dsimp only at h
  have hh : halfDatapath s.descriptor = true := by
    simp [halfDatapath, hm, hg, hw]
  have hr : resultColumns s.descriptor = 128 := by
    simp [resultColumns, hh, hn]
  split at h
  · rename_i hc
    obtain ⟨-, -, -, hcol, hcols⟩ := hc
    rw [hr] at hcols
    have key : cell.column = base % 2 ^ 16 + col ∧
        (cell.cta = s.lowCta ∨ cell.cta = s.highCta) := by
      split at h <;> (injection h with h; subst h; refine ⟨rfl, ?_⟩; dsimp only; split <;> simp)
    exact ⟨key.1, by omega, by omega, key.2⟩
  · cases h

private theorem aCell_cols {s : OperandSpec} {index : Nat} {cell : Cell} {b : Nat} {a : Nat}
    (hk : s.descriptor.kind.k * s.descriptor.kind.width = 32) (hs : s.aTmem = some a)
    (h : aCell s index = some (cell, b)) :
    a % 2 ^ 16 ≤ cell.column ∧ cell.column < a % 2 ^ 16 + 8 ∧ a % 2 ^ 16 + 8 ≤ 512 ∧
      (cell.cta = s.lowCta ∨ cell.cta = s.highCta) := by
  unfold aCell at h
  dsimp only at h
  rw [hs] at h
  simp only [Option.bind_some, hk] at h
  split at h
  · rename_i hc
    obtain ⟨-, -, hlt, -⟩ := hc
    have key : a % 2 ^ 16 ≤ cell.column ∧ cell.column < a % 2 ^ 16 + 8 ∧
        (cell.cta = s.lowCta ∨ cell.cta = s.highCta) := by
      injection h with h
      injection h with h
      subst h
      dsimp only
      refine ⟨by omega, by omega, ?_⟩
      split <;> simp
    exact ⟨key.1, key.2.1, by omega, key.2.2⟩
  · cases h

private theorem aCell_none {s : OperandSpec} {index : Nat} (hs : s.aTmem = none) :
    aCell s index = none := by
  unfold aCell
  simp [hs]

private theorem qk_shape : Lib.qkDesc.m = 64 ∧ Lib.qkDesc.n = 128 ∧ Lib.qkDesc.ws = false ∧
    Lib.qkDesc.group = .one := ⟨rfl,rfl,rfl,rfl⟩

private theorem pv_shape : Lib.pvDesc.m = 64 ∧ Lib.pvDesc.n = 128 ∧ Lib.pvDesc.ws = false ∧
    Lib.pvDesc.group = .one ∧ Lib.pvDesc.kind.k * Lib.pvDesc.kind.width = 32 :=
  ⟨rfl,rfl,rfl,rfl,by decide⟩

/-- **The cells of an MMA issue are in its CTA, below column 512**: a result cell written, an
accumulator cell read, an A cell read. -/
public theorem mma_cells {x : EvId} {cell : Cell} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) (h : X.MmaAccess x cell) :
    cell.cta = x.1/L.block ∧ cell.column < 512 := by
  obtain ⟨g,k⟩ := x
  have issue : ∀ {d s acc mask}, X.MmaIssue (g,k) d s acc mask →
      s.lowCta = g/L.block ∧ s.highCta = g/L.block ∧
      ((s.descriptor.m = 64 ∧ s.descriptor.n = 128 ∧ s.descriptor.ws = false ∧
        s.descriptor.group = .one) ∧ (∀ a, s.aTmem = some a →
          s.descriptor.kind.k * s.descriptor.kind.width = 32)) := by
    intro d s acc mask ⟨pc,he⟩
    obtain ⟨-,lo,hi,b,qk|pv⟩ := Mma.Export.columns hp hX hf base he
    · obtain ⟨j,-,-,none,desc⟩ := qk
      rw [desc]
      exact ⟨lo,hi,qk_shape,fun a h => by rw [none] at h; cases h⟩
    · obtain ⟨j,-,-,-,desc⟩ := pv
      rw [desc]
      obtain ⟨hm,hn,hw,hg,hk⟩ := pv_shape
      exact ⟨lo,hi,⟨hm,hn,hw,hg⟩,fun _ _ => hk⟩
  rcases h with ⟨d,s,acc,mask,row,col,hi,hw⟩ | ⟨d,s,mask,row,col,hi,hr⟩ |
    ⟨d,s,acc,mask,index,b,hi,ha⟩
  · obtain ⟨lo,hg,⟨hm,hn,hws,hgr⟩,-⟩ := issue hi
    obtain ⟨hc,hl,hb,cta⟩ := resultCell_cols hm hgr hws hn (writeCell_resultCell hw)
    exact ⟨by rcases cta with c|c <;> simp [c,lo,hg],by omega⟩
  · obtain ⟨lo,hg,⟨hm,hn,hws,hgr⟩,-⟩ := issue hi
    obtain ⟨hc,hl,hb,cta⟩ := resultCell_cols hm hgr hws hn hr
    exact ⟨by rcases cta with c|c <;> simp [c,lo,hg],by omega⟩
  · obtain ⟨lo,hg,-,hk⟩ := issue hi
    cases hs : s.aTmem with
    | none => rw [aCell_none hs] at ha; cases ha
    | some a =>
      obtain ⟨h1,h2,h3,cta⟩ := aCell_cols (hk a hs) hs ha
      exact ⟨by rcases cta with c|c <;> simp [c,lo,hg],by omega⟩

/-- **A result cell of an MMA issue**: the issue writes the 128 columns at its destination, in its
CTA; a QK issue's destination is a score buffer, a PV issue's the accumulator at column 256. -/
public theorem mma_write_cell {x : EvId} {cell : Cell} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) (h : X.MmaCell x cell) :
    ∃ pc d s acc mask, X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩ ∧
      cell.cta = x.1/L.block ∧ d ≤ cell.column ∧ cell.column < d + 128 ∧
      s.lowCta = x.1/L.block ∧ s.highCta = x.1/L.block ∧
      ((∃ j : Fin 8, pc = Lib.qkIssue j ∧ (d = 0 ∨ d = 128) ∧ s.descriptor = Lib.qkDesc) ∨
        ∃ j : Fin 8, pc = Lib.pvIssue j ∧ d = 256 ∧ s.descriptor = Lib.pvDesc) := by
  obtain ⟨g,k⟩ := x
  obtain ⟨d,s,acc,mask,row,col,⟨pc,he⟩,hw⟩ := h
  obtain ⟨-,lo,hi,b,qk|pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j,hpc,hd,-,desc⟩ := qk
    obtain ⟨hm,hn,hws,hgr⟩ := qk_shape
    rw [← desc] at hm hn hws hgr
    obtain ⟨hc,hl,hb,cta⟩ := resultCell_cols hm hgr hws hn (writeCell_resultCell hw)
    have hb2 : b % 2 < 2 := Nat.mod_lt _ (by omega)
    refine ⟨pc,d,s,acc,mask,he,?_,by omega,by omega,lo,hi,.inl ⟨j,hpc,by omega,desc⟩⟩
    rcases cta with c|c <;> simp [c,lo,hi]
  · obtain ⟨j,hpc,hd,-,desc⟩ := pv
    obtain ⟨hm,hn,hws,hgr,-⟩ := pv_shape
    rw [← desc] at hm hn hws hgr
    obtain ⟨hc,hl,hb,cta⟩ := resultCell_cols hm hgr hws hn (writeCell_resultCell hw)
    refine ⟨pc,d,s,acc,mask,he,?_,by omega,by omega,lo,hi,.inr ⟨j,hpc,hd,desc⟩⟩
    rcases cta with c|c <;> simp [c,lo,hi]

/-- **An accumulator read of an MMA issue is a write of the same cell**: every MMA of the kernel
has zero output masks, one CTA in its group and `M = 64`. -/
public theorem mma_read_write {x : EvId} {cell : Cell} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) (h : X.MmaReadCell x cell) : X.MmaCell x cell := by
  obtain ⟨g,k⟩ := x
  obtain ⟨d,s,mask,row,col,⟨pc,he⟩,hr⟩ := h
  obtain ⟨hmask,-,-,b,qk|pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j,-,-,-,desc⟩ := qk
    obtain ⟨hm,-,-,hgr⟩ := qk_shape
    rw [← desc] at hm hgr
    subst hmask
    exact ⟨d,s,true,[0,0,0,0],row,col,⟨pc,he⟩,writeCell_zeroMask hgr hm hr⟩
  · obtain ⟨j,-,-,-,desc⟩ := pv
    obtain ⟨hm,-,-,hgr,-⟩ := pv_shape
    rw [← desc] at hm hgr
    subst hmask
    exact ⟨d,s,true,[0,0,0,0],row,col,⟨pc,he⟩,writeCell_zeroMask hgr hm hr⟩

/-- **An A cell of an MMA issue** is in its CTA, in the eight columns at its A address. -/
public theorem mma_a_range {x : EvId} {cell : Cell} {pc d s acc mask a} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some)
    (he : X.get x = some ⟨pc,.tc (.mma d s acc mask)⟩) (hs : s.aTmem = some a)
    (h : X.MmaACell x cell) : cell.cta = x.1/L.block ∧ a ≤ cell.column ∧ cell.column < a + 8 := by
  obtain ⟨g,k⟩ := x
  obtain ⟨d',s',acc',mask',index,b,⟨pc',he'⟩,hc⟩ := h
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨-,-,rfl,-,-,-⟩ := he'
  obtain ⟨-,lo,hi,b',qk|pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j,-,-,none,-⟩ := qk
    rw [none] at hs
    cases hs
  · obtain ⟨j,-,-,hat,desc⟩ := pv
    have ha : a = 128*((b'-1)%2)+8*j.val := by rw [hat] at hs; exact (Option.some.inj hs).symm
    have kk : s.descriptor.kind.k * s.descriptor.kind.width = 32 := by
      rw [desc]
      obtain ⟨-,-,-,-,hk⟩ := pv_shape
      exact hk
    obtain ⟨h1,h2,-,cta⟩ := aCell_cols kk hs hc
    have hmod : a % 2^16 = a := by omega
    refine ⟨by rcases cta with c|c <;> simp [c,lo,hi],by omega,by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Shared.KvCover -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX AsyncCopy
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

/-- **No commit to one slot's empty barrier lies between an MMA that reads the slot and the next
commit** when the MMA's PV ordinal is within two of the commit's. -/
private theorem commits_stable {Q L m X g jc kR sp c} {σ : Fin 3} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,jc) = some ⟨2546,.tc (.commit sp)⟩) (hmb : sp.mbar = KV.Ring.empty.obj L c σ)
    (lt : kR < jc)
    (ord : V5.pollRound 2510 ((X.tr g).take jc) ≤ V5.pollRound 2510 ((X.tr g).take kR)+2) :
    ((X.tr g).take kR).countP (commitsTo (KV.Ring.empty.obj L c σ)) =
      ((X.tr g).take jc).countP (commitsTo (KV.Ring.empty.obj L c σ)) := by
  have warp := Mma.Export.commit_warp hp hX hf get
  obtain ⟨-,-,slot⟩ := KV.slot_of_commit hp hX hf get hmb
  have mono := countP_take_mono (commitsTo (KV.Ring.empty.obj L c σ)) (X.tr g) lt.le
  by_contra ne
  obtain ⟨c',lt',x,hx,hc,cnt⟩ := exists_nth (commitsTo (KV.Ring.empty.obj L c σ)) (X.tr g)
    (show ((X.tr g).take kR).countP (commitsTo (KV.Ring.empty.obj L c σ)) <
      ((X.tr g).take jc).countP (commitsTo (KV.Ring.empty.obj L c σ)) by omega)
  have after : kR ≤ c' := by
    by_contra before
    have step := countP_take_mono (commitsTo (KV.Ring.empty.obj L c σ)) (X.tr g)
      (show c'+1 ≤ kR by omega)
    rw [show ((X.tr g).take (c'+1)).countP _ = _ from countP_take_succ (X := X) hx hc] at step
    omega
  obtain ⟨sp',kind,hm'⟩ := MbarRing.Notify.commit_of_commitsTo hc
  obtain ⟨pc,kd⟩ := x
  change kd = _ at kind
  subst kind
  have get' : X.get (g,c') = some ⟨pc,.tc (.commit sp')⟩ := hx
  obtain ⟨rfl,-,slot'⟩ := KV.slot_of_commit hp hX hf get' hm'
  have le : V5.pollRound 2510 ((X.tr g).take c') ≤ V5.pollRound 2510 ((X.tr g).take jc) :=
    countP_take_mono (V5.okPollAt 2510) (X.tr g) lt'.le
  have ge : V5.pollRound 2510 ((X.tr g).take kR) ≤ V5.pollRound 2510 ((X.tr g).take c') :=
    countP_take_mono (V5.okPollAt 2510) (X.tr g) after
  have distinct : V5.pollRound 2510 ((X.tr g).take c') ≠ V5.pollRound 2510 ((X.tr g).take jc) := by
    intro same
    exact absurd (Mma.Export.empty_unique hp hX hf words warp get' get same) (by omega)
  have := σ.isLt
  have pos := (Mma.Export.empty_poll_bounds hp hX hf warp get').1
  omega

/-- **The MMA lane's reads of a released use cover its slot**: the premise `hcover` of
`SingleTmaRing.copies_chain` for slot `σ` of CTA `c`, at byte `l`. -/
theorem hcover {Q L m X c} {σ : Fin 3} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (rows : MbarRows Q L X) (hu : NoUbOutside L X) {l : Loc} (hsp : l.space = .shared)
    (hlc : l.cta = c) (hl : Iface.InSlot L σ.val l.addr) (u : Nat) :
    ∀ jc pc sp, X.get (((KV.decl Q L X c).slot σ).cm,jc) = some ⟨pc,.tc (.commit sp)⟩ →
      sp.mbar = ((KV.decl Q L X c).slot σ).empty →
      ((X.tr ((KV.decl Q L X c).slot σ).cm).take jc).countP
        (commitsTo ((KV.decl Q L X c).slot σ).empty) = u →
      ∃ kR isB idx, X.TcAsync (((KV.decl Q L X c).slot σ).cm,kR) ∧
        SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (((KV.decl Q L X c).slot σ).cm,kR) = u ∧
        u+1 ≤ V5.okPolls ((KV.decl Q L X c).slot σ).full
          ((X.tr ((KV.decl Q L X c).slot σ).cm).take kR) ∧
        AsyncCovers X (((KV.decl Q L X c).slot σ).cm,kR) (.mmaRead isB idx) l ∧
        ∀ w ws, AsyncObserved X (((KV.decl Q L X c).slot σ).cm,kR) .mmaDone w true ws →
          X.AsyncPresent (((KV.decl Q L X c).slot σ).cm,kR) (.mmaRead isB idx) := by
  intro jc pc sp get hmb hcnt
  change X.get (KV.leader L X c 7,jc) = _ at get
  change sp.mbar = KV.Ring.empty.obj L c σ at hmb
  change ((X.tr (KV.leader L X c 7)).take jc).countP (commitsTo (KV.Ring.empty.obj L c σ)) = u
    at hcnt
  obtain ⟨hpc,hcta,hslot⟩ := KV.slot_of_commit hp hX hf get hmb
  subst hpc
  have warp := Mma.Export.commit_warp hp hX hf get
  have hg := V5.Frame.lt_of_get hX get
  have key := Mma.Export.commit_covers hp hX hf words hu get
  obtain ⟨base,a,hb,ha,hsum⟩ : ∃ base a, (base = L.sharedBase+32768*σ.val ∨
      base = L.sharedBase+98304+32768*σ.val) ∧ a<32768 ∧ base+a = l.addr := by
    unfold Iface.InSlot at hl
    rcases hl with ⟨lo,hi⟩|⟨lo,hi⟩
    · exact ⟨_,l.addr-(L.sharedBase+32768*σ.val),.inl rfl,by omega,by omega⟩
    · exact ⟨_,l.addr-(L.sharedBase+98304+32768*σ.val),.inr rfl,by omega,by omega⟩
  obtain ⟨kR,lt,pc',dst,s,acc,mask,idx,get',hbl,ord⟩ := key base (by
    rw [hslot]; exact hb) a ha
  have hloc : (⟨.shared,KV.leader L X c 7/L.block,base+a⟩ : Loc) = l := by
    rcases l with ⟨s1,c1,a1⟩
    simp only at hsp hlc hsum ⊢
    simp only [Loc.mk.injEq]
    exact ⟨hsp.symm,hcta.trans hlc.symm,hsum⟩
  rw [hloc] at hbl
  have stable := commits_stable hp hX hf words get hmb lt ord
  obtain ⟨-,-,σ',hbyte,T,n,le,ltn,slotn,bound⟩ := Mma.Export.read_slot hp hX hf words get'
  obtain ⟨-,hs'⟩ := hbyte idx l hbl
  obtain rfl : σ' = σ := Fin.ext (Iface.inSlot_unique σ'.isLt σ.isLt hs' hl)
  have credit := KV.read_credit hp hX hf words rows hg warp hcta bound le ltn slotn
  have hMI : X.MmaIssue (KV.leader L X c 7,kR) dst s acc mask := ⟨pc',get'⟩
  have hbl' : s.byteLoc (if true then .b else .a) idx = some l := by simpa using hbl
  refine ⟨kR,true,idx,.inl ⟨dst,s,acc,mask,pc',get'⟩,?_,?_,Lib.covers_of_byteLoc hMI hbl',
    fun w ws hob => observed_mmaRead hX hMI hbl' hob⟩
  · exact stable.trans hcnt
  · rw [← hcnt,← stable]
    exact credit

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Mbar.CreditDef -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.V5.Progress PTX.MbarRing MbarRow
open PTX.V5.Domain (commitsTo)

/-- A waiting consumer permits at most one outstanding issue on its own slot.
The producer can already have issued the notification that will unblock it. -/
@[expose] def Credit (L : Launch) (m : Mem0) (X : Execution) (o : Object) :=
  ∀ c g, Waiting L m X o c g → (X.tr (KV.leader L X c 7)).countP (commitsTo (o.loc L c))
    ≤ V5.okPolls (o.loc L c) (X.tr g)+1

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Mbar.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress
open PTX.V5.Core (countP_take_mono)

/-- A lane that passed publication has a first publication event from every
data warp in its CTA, even if a worker wait is still pending. -/
theorem data_published {Q L m X g y} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (phase : 2≤(X.tr g).countP (Execution.isBarId 1)) (cta : y/L.block=g/L.block)
    (low : y%L.block<128) : ∃ v, X.get (y,v)=some ⟨573,.bar 1 none .sync⟩ ∧
      ((X.tr y).take v).countP (Execution.isBarId 1)=0 := by
  have allBar : 2≤((X.tr g).take (X.tr g).length).countP (Execution.isBarId 1) := by simpa
  obtain ⟨a,pc,cnt,md,_,bar,zero⟩ := BarOrder.nth_bar (q := 0) (by omega : 0+1≤_ )
    (X := X) (g := g) (id := 1) (f := (X.tr g).length)
  obtain ⟨b,_,_,_,bl,_,one⟩ := BarOrder.nth_bar (q := 1) allBar
  have ab : a<b := by
    by_contra! rev
    have mono := countP_take_mono (Execution.isBarId 1) (X.tr g) rev
    omega
  obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block bar
  obtain ⟨v,p,sync,ord⟩ := Shared.member_sync hp hX bar (by omega) cta
  obtain rfl := Export.first_data_sync hp hX sync low (ord.trans zero)
  exact ⟨v,sync,ord.trans zero⟩

/-- Passing the first CTA publication barrier exposes all twelve initializer events
in the elected prologue lane, even if the observer's next event has not fired. -/
theorem init_present {Q L m X g} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (phase : 2≤(X.tr g).countP (Execution.isBarId 1)) (j : Fin 12) :
    ∃ y u, X.get (y,u)=some ⟨134+4*j.val,.mbInit (MbarRow.loc L g (MbarRow.initOffset j)) 1⟩ ∧
      y/L.block=g/L.block ∧ ((X.tr y).take (u+1)).countP (Execution.isBarId 1)=0 := by
  let c := g/L.block
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have w := KV.leader_warp (X := X) hp hc (by decide : 0<8)
  have w0 := w.2.2
  obtain ⟨v,sync,zero⟩ := data_published hp hX phase w.2.1 (by omega)
  obtain ⟨u,uv,init⟩ := Prologue.Export.initialized hp hX sync (by simp) (by decide) (by decide)
    (by omega) (Warp.leader_wins hp hX hc (by decide : 0<8)) j
  refine ⟨_,u,by simpa only [MbarRow.loc,w.2.1] using init,w.2.1,?_⟩
  have bound := countP_take_mono (Execution.isBarId 1) (X.tr (KV.leader L X c 0)) uv
  rw [zero] at bound
  exact Nat.le_zero.mp bound

/-- Every post-publication user sees the initializer through barrier 1 in base causality. -/
theorem published_at {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (site : Export.afterInit e.pc) (j : Fin 12) :
    ∃ v, X.MbInit v (MbarRow.loc L g (MbarRow.initOffset j)) 1 ∧
      baseCausality L X v (g,k) := by
  have hg := lt_of_get hX he
  have phase := Export.after_initialization hp hX he nu site
  have full := (List.take_sublist k (X.tr g)).countP_le (p := Execution.isBarId 1)
  obtain ⟨y,u,get,cta,zero⟩ := init_present hp hX hg (phase.trans full) j
  refine ⟨(y,u),⟨_,get⟩,Shared.publication_handoff hp hX y g u k
    ⟨lt_of_get hX get,hg,cta⟩ (List.getElem?_eq_some_iff.mp he).1 ?_⟩
  dsimp only
  omega

theorem next_published {Q L m X g pc l q ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q ok ac sc⟩)
    (site : Export.afterInit pc) (j : Fin 12) :
    X.objects (MbarRow.loc L g (MbarRow.initOffset j)) ≠ [] := by
  have hg := hn.lt
  obtain ⟨Y,hY,pref,get⟩ := hn
  have phase := Export.after_initialization hp hY get (by simp) site
  rw [pref] at phase
  obtain ⟨y,u,get,_,_⟩ := init_present hp hX hg phase j
  obtain ⟨i,r,rec,_⟩ := init_record_of_objectsOk hX.tma.2.2.1 (e := (y,u)) ⟨_,get⟩
  intro nil
  simp [nil] at rec

/-- An event after initialization exposes every initializer record of its CTA. -/
theorem event_published {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (site : Export.afterInit e.pc) (j : Fin 12) :
    X.objects (MbarRow.loc L g (MbarRow.initOffset j)) ≠ [] := by
  have phase := Export.after_initialization hp hX he nu site
  have full := (List.take_sublist k (X.tr g)).countP_le (p := Execution.isBarId 1)
  obtain ⟨y,u,get,_,_⟩ := init_present hp hX (lt_of_get hX he) (phase.trans full) j
  obtain ⟨i,r,rec,_⟩ := init_record_of_objectsOk hX.tma.2.2.1 (e := (y,u)) ⟨_,get⟩
  intro nil
  simp [nil] at rec

/-- An event that occurs (in the trace, or the lane's next) after initialization exposes every
initializer record of its CTA. -/
theorem occ_published {Q L m X g k} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k e)
    (nu : ∀ f, e.kind≠.ub f) (site : Export.afterInit e.pc) (j : Fin 12) :
    X.objects (MbarRow.loc L g (MbarRow.initOffset j)) ≠ [] := by
  have phase := Export.after_initialization_occ hp hX hf he nu site
  have full := (List.take_sublist k (X.tr g)).countP_le (p := Execution.isBarId 1)
  obtain ⟨y,u,get,_,_⟩ := init_present hp hX (he.lt hX) (phase.trans full) j
  obtain ⟨i,r,rec,_⟩ := init_record_of_objectsOk hX.tma.2.2.1 (e := (y,u)) ⟨_,get⟩
  intro nil
  simp [nil] at rec

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar

end
end

/-! ## Protocol.Tmem.AccessInfo -/

section

/-! # The Tensor Memory accesses of the kernel

Every access is a launched thread's MMA, load or store of a cell of its own CTA below column 512;
the kernel issues no copy and no shift (`Tmem.AccessCp.AccessInfoCp`). The load and store cells
are the `16x32bx2` cells of the buffers of `Tmem.ld_static` and `Tmem.st_static`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem kernel_noShift :
    kernel.code.all (fun ins => !V5.Cert.Scan.tcShiftOp ins.op) = true := by
  decide +kernel

/-- **The kernel issues no `tcgen05.shift`.** -/
public theorem no_shift (hX : Consistent L kernel Assumptions.all m X) :
    ∀ i s, ¬ X.ShiftIssue i s := fun _ s ⟨_,he⟩ =>
  V5.Cert.no_shift_of_code hX kernel_noShift he s rfl

/-- The cell of a `16x32bx2` access of at most 64 registers at a buffer base column at most 256. -/
private theorem cell_cols {L : Launch} {g a j off : Nat} (hj : j < 64) (hoff : off = 64 ∨ off = 32)
    (ha : a % 2^16 ≤ 256) :
    (tcDataCell L g (.s16x32bx2 off) a j).column < 512 := by
  unfold tcDataCell TcShape.base TcShape.columnIn
  dsimp only
  split <;> omega

/-- **Every Tensor Memory access of the kernel is a thread's MMA, load or store, of a cell of its
own CTA below column 512, and there is no shift.** -/
public theorem access_info (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) : Tmem.AccessCp.AccessInfoCp L X := by
  have noShift : ∀ i s, ¬ X.ShiftIssue i s := fun i s ⟨pc,he⟩ =>
    V5.Cert.no_shift_of_code hX kernel_noShift he s rfl
  refine ⟨fun {e cell} ha => ?_, noShift⟩
  obtain ⟨g,k⟩ := e
  have low : ∀ {ev}, X.get (g,k) = some ev → g < L.threads := fun he => V5.Frame.lt_of_get hX he
  rcases ha with hm | ⟨j,a,vals,sh,hld,hj,rfl⟩ | ⟨a,vals,sh,j,hst,hj,rfl⟩ | hc | ⟨s,hs,-⟩ | ⟨s,hs,-⟩
  · have issue : ∃ d s acc mask, X.MmaIssue (g,k) d s acc mask := by
      rcases hm with ⟨d,s,acc,mask,-,-,hi,-⟩ | ⟨d,s,mask,-,-,hi,-⟩ | ⟨d,s,acc,mask,-,-,hi,-⟩
      · exact ⟨d,s,acc,mask,hi⟩
      · exact ⟨d,s,true,mask,hi⟩
      · exact ⟨d,s,acc,mask,hi⟩
    obtain ⟨d,s,acc,mask,pc,he⟩ := issue
    obtain ⟨cta,col⟩ := mma_cells hp hX hf base hm
    exact ⟨low he,cta,col,.inl ⟨d,s,acc,mask,pc,he⟩⟩
  · obtain ⟨pc,he⟩ := hld
    obtain ⟨i,k',hk,hpc,rfl,hlen⟩ := ld_static hp hX hf base he
    have col := cell_cols (L := L) (g := g) (a := a) (j := j) (off := 64) (by omega) (.inl rfl)
      (by rcases hpc with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> omega)
    exact ⟨low he,rfl,col,.inr (.inr (.inl ⟨a,vals,_,pc,he⟩))⟩
  · obtain ⟨pc,he⟩ := hst
    obtain ⟨i,k',hk,hpc⟩ := st_static hp hX hf base he
    rcases hpc with ⟨hpc,ha,hsh,hlen⟩ | ⟨hpc,ha,hsh,hlen⟩
    · subst hsh
      have col := cell_cols (L := L) (g := g) (a := a) (j := j) (off := 64) (by omega)
        (.inl rfl) (by omega)
      exact ⟨low he,rfl,col,.inr (.inr (.inr ⟨a,vals,_,pc,he⟩))⟩
    · subst hsh
      have col := cell_cols (L := L) (g := g) (a := a) (j := j) (off := 32) (by omega)
        (.inr rfl) (by omega)
      exact ⟨low he,rfl,col,.inr (.inr (.inr ⟨a,vals,_,pc,he⟩))⟩
  · obtain ⟨c,-,-,-,hi,-⟩ := hc
    exact (Lib.no_cp hX _ c hi).elim
  · exact (noShift _ s hs).elim
  · exact (noShift _ s hs).elim

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Mbar.Users -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar
open PTX MbarRow

private abbrev HasOffset (n : Nat) := ∃ j, n=initOffset j

private theorem ready : ∀ s, HasOffset (Iface.kvReady s) := by decide
private theorem empty : ∀ s, HasOffset (Iface.kvEmpty s) := by decide
private theorem score : ∀ s, HasOffset (Iface.sReady s) := by decide
private theorem prob : ∀ s, HasOffset (Iface.pReady s) := by decide

private theorem post {Q L X g k e l} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some e) (hm : RowCert.MbarOf e l) (late : 574≤e.pc) :
    Export.afterInit e.pc ∧ ∃ j, l=loc L g (initOffset j) := by
  have pick {n} (addr : l=loc L g n) (h : HasOffset n) : ∃ j, l=loc L g (initOffset j) := by
    obtain ⟨j,rfl⟩ := h
    exact ⟨_,addr⟩
  have cp : ∀ p ∈ ([2389,2391,2394,2396,2404,2406,2410,2412] : List Nat),
      Export.afterInit p := by simp [Export.afterInit]
  cases mbar_use rows hg he hm with
  | startup _ h | dispatch _ h => cases h
  | prologue span _ => exact (Nat.not_lt_of_ge late span.2.2).elim
  | loader _ h =>
    cases h with
    | emptyWait pc addr _ => exact ⟨pc ▸ (by decide),pick addr (empty _)⟩
    | readyArrive pc _ addr _ => exact ⟨pc ▸ (by decide),pick addr (ready _)⟩
    | readyCopy pc _ addr _ => exact ⟨cp _ pc,pick addr (ready _)⟩
  | mma _ h =>
    cases h with
    | readyWait pc addr _ => exact ⟨pc ▸ (by decide),pick addr (ready _)⟩
    | pWait pc addr _ => exact ⟨pc ▸ (by decide),pick addr (prob _)⟩
    | sCommit pc addr _ => exact ⟨pc ▸ (by decide),pick addr (score _)⟩
    | emptyCommit pc addr _ => exact ⟨pc ▸ (by decide),pick addr (empty _)⟩
    | doneCommit pc addr _ => exact ⟨pc ▸ (by decide),⟨10,addr⟩⟩
    | finalCommit pc addr _ => exact ⟨pc ▸ (by decide),⟨11,addr⟩⟩
  | softmax _ h =>
    cases h with
    | pArrive pc _ addr _ => exact ⟨pc ▸ (by decide),pick addr (prob _)⟩
    | sWait pc addr _ => exact ⟨pc ▸ (by decide),pick addr (score _)⟩
    | oWait pc addr _ => exact ⟨pc ▸ (by decide),⟨10,addr⟩⟩
  | epilogue _ h =>
    cases h with
    | finalWait pc addr _ => exact ⟨pc ▸ (by decide),⟨11,addr⟩⟩

theorem post_publication {Q L m X g k e l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (rows : MbarRows Q L X)
    (he : X.get (g,k)=some e) (hm : RowCert.MbarOf e l) (late : 574≤e.pc) :
    ∃ v n, X.MbInit v l n ∧ InitPublished L X v (g,k) l := by
  obtain ⟨site,j,rfl⟩ := post rows (V5.Frame.lt_of_get hX he) he hm late
  have nu (f : Fault) : e.kind≠.ub f := by
    obtain ⟨p,kd⟩ := e
    rintro rfl
    cases hm
  obtain ⟨v,hv,ord⟩ := published_at hp hX he nu site j
  exact ⟨v,1,hv,.inl ord⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar

end
end

/-! ## Protocol.Tmem.Wrote -/

section

public section

/-! # A write has a value

The kernel has no `tcgen05.cp` and no `tcgen05.shift`, so a write of a Tensor Memory cell is an
MMA result or a store. A store's value is the register it stores (`StoreValue`); the result of a
done MMA is derived (`CompletedValues`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **A store's value.** -/
theorem store_value (h : StoreCell L X st cell) : ∃ v, StoreValue L X st cell v := by
  obtain ⟨a, vals, sh, j, hs, hj, hc⟩ := h
  exact ⟨vals[j], a, vals, sh, j, hs, List.getElem?_eq_getElem hj, hc⟩

/-- **A write has a value**: the result of a done MMA, or the word of a store. -/
theorem wrote_of (hX : Consistent L kernel Assumptions.all m X)
    {src : EvId} {cell : Cell} (hCV : ∀ d s acc mask, X.MmaIssue src d s acc mask →
      X.MmaCell src cell → CompletedValues L Assumptions.all X src) (hw : TmemWrite L X src cell)
    (hdone : X.MmaCell src cell → X.async.mmaDone src = true) :
    ∃ value, Wrote L Assumptions.all X src cell value := by
  rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hm | hs
  · obtain ⟨d, s, acc, mask, row, col, hi, hc⟩ := hm
    have hmc : X.MmaCell src cell := ⟨d, s, acc, mask, row, col, hi, hc⟩
    obtain ⟨v, hv⟩ := hCV d s acc mask hi hmc (hdone hmc) cell hmc
    exact ⟨v, .inl hv⟩
  · obtain ⟨v, hv⟩ := store_value hs
    exact ⟨v, .inr (.inl hv)⟩

/-- An event has one kind. -/
theorem get_tc_inj {e : EvId} {pc pc' : Nat} {k k' : TcKind}
    (h : X.get e = some ⟨pc, .tc k⟩) (h' : X.get e = some ⟨pc', .tc k'⟩) : k = k' := by
  rw [h] at h'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq] at h'
  exact h'.2

/-- **An MMA written before another MMA of another accumulator is done.** -/
theorem mma_done_of_wb (hX : Consistent L kernel Assumptions.all m X) {src r : EvId}
    {pcs pcr ds dr : Nat} {ss sr : OperandSpec} {as ar : Bool} {ms mr : List Nat}
    (hs : X.get src = some ⟨pcs, .tc (.mma ds ss as ms)⟩)
    (hr : X.get r = some ⟨pcr, .tc (.mma dr sr ar mr)⟩) (hne : ds ≠ dr)
    (h : WriteBefore L X src r) : X.async.mmaDone src = true := by
  rcases h with (hdn | hpl) | ⟨⟨a, v, sh, hst⟩, -⟩ | ⟨-, -, c, d, s, acc, mask, hcp, -⟩
  · exact hdn.done hX.tcCommit
  · obtain ⟨-, -, d1, s1, a1, m1, d2, s2, a2, m2, ⟨p1, h1⟩, ⟨p2, h2⟩, same⟩ := hpl
    have e1 := get_tc_inj hs h1
    have e2 := get_tc_inj hr h2
    simp only [TcKind.mma.injEq] at e1 e2
    exact absurd (e1.1.trans (same.1.trans e2.1.symm)) hne
  · obtain ⟨pc, hst⟩ := hst
    cases get_tc_inj hs hst
  · obtain ⟨pc, hcp⟩ := hcp
    cases get_tc_inj hs hcp

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Mbar.Preload -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 MbarRow

private theorem third_position {Q L m X g k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 0 cnt .sync⟩)
    (ord : ((X.tr g).take k).countP (Execution.isBarId 0)=2) (low : g%L.block<32) :
    ∃ u e, X.get (g,u)=some e ∧ 180≤e.pc ∧ e.pc<574 ∧ ∀ f, e.kind≠.ub f := by
  have later : (180≤pc ∧ pc<574) ∨
      1≤((X.tr g).take k).countP (Execution.isBarId 1) := by
    obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hp.block he
    · cases one.1
    · obtain ⟨_,rfl,_⟩ := full
      have hit := (Export.final_late hp hX he).mpr (by omega)
      change (pc==2850 || pc==2853)=true at hit
      simp only [Bool.or_eq_true,beq_iff_eq] at hit
      rcases hit with rfl|rfl
      · exact .inr (by have h := Export.after_initialization hp hX he (by simp) (by decide); omega)
      · exact .inr (Export.exit_sync_publication hp hX he)
    · have h : ∀ p ∈ BarRow.halfZeroSites, (180≤p ∧ p<574) ∨ Export.afterInit p := by
        simp [BarRow.halfZeroSites,Export.afterInit]
      rcases h pc half.2.2 with r|post
      · exact .inl r
      · exact .inr (by have h := Export.after_initialization hp hX he (by simp) post; omega)
  rcases later with ⟨lo,hi⟩|phase
  · exact ⟨k,_,he,lo,hi,by simp⟩
  · obtain ⟨u,p,c,mode,_,bar,zero⟩ := BarOrder.nth_bar (q := 0) phase
    obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block bar
    obtain rfl := Export.first_data_sync hp hX bar (by omega) zero
    exact ⟨u,_,bar,by decide,by decide,by simp⟩

private theorem init_epoch {Q L X g k pc l} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨pc,.mbInit l 1⟩) :
    ((X.tr g).take (k+1)).countP (Execution.isBarId 0)=2 := by
  obtain ⟨j,pos,_,_,low,_⟩ := init_info rows hg he
  have range := (by decide : ∀ j : Fin 12, 27≤134+4*j.val ∧ 134+4*j.val<574) j
  have use := rows.prologue.2 hg he (by
    change PrologueAt L g pc; exact ⟨by omega,pos ▸ range⟩) (l := l) rfl
  cases use with
  | init _ _ _ _ _ _ _ count _ =>
    rw [List.take_add_one,show (X.tr g)[k]?=_ from he,List.countP_append,count]
    rfl
  | preloadArrive _ _ _ kind => cases kind
  | preloadCopy _ _ _ kind => obtain ⟨_,_,bad,_⟩ := kind; cases bad

theorem preload_published {Q L m X g k e l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (rows : MbarRows Q L X)
    (he : X.get (g,k)=some e) (hm : RowCert.MbarOf e l) (early : e.pc<574)
    (ordinary : ∀ n, e.kind≠.mbInit l n) :
    ∃ v n, X.MbInit v l n ∧ InitPublished L X v (g,k) l := by
  have hg := lt_of_get hX he
  have layout : g%L.block<128 ∧ 180<e.pc ∧ ∃ j, l=loc L g (initOffset j) := by
    cases mbar_use rows hg he hm with
    | startup _ h | dispatch _ h => cases h
    | prologue atPc h =>
      have warp := atPc.1
      refine ⟨by omega,?_⟩
      cases h with
      | init _ _ _ kind _ _ _ _ _ => exact (ordinary 1 kind).elim
      | preloadArrive s pc addr _ =>
        have b := (by decide : ∀ s : Fin 3, 180<([193,237,279] : List Nat)[s.val]!) s
        refine ⟨by omega,⟨2*s.val,by omega⟩,?_⟩
        rw [addr]; fin_cases s <;> rfl
      | preloadCopy s pc addr _ =>
        have b := (by decide : ∀ s, (preloadCopies s).all (180<·)) s
        exact ⟨of_decide_eq_true (List.all_eq_true.mp b _ pc),⟨2*s.val,by omega⟩,by
          rw [addr]; fin_cases s <;> rfl⟩
    | epilogue h _ | softmax h _ | mma h _ | loader h _ =>
      simp only [EpilogueAt,SoftmaxAt,MmaAt,LoaderAt] at h
      omega
  obtain ⟨low,lo,j,rfl⟩ := layout
  have nu (f : Fault) : e.kind≠.ub f := by obtain ⟨p,kd⟩ := e; rintro rfl; cases hm
  have phase := Prologue.Export.preload_phase hp hX he nu lo early
  obtain ⟨a,pc,cnt,mode,ak,bar,ord⟩ := BarOrder.nth_bar (q := 2) phase
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block bar
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hc : g/L.block<L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cta,warp⟩ := KV.leader_warp (X := X) hp hc (by decide : 0<8)
  obtain ⟨i,p,c,sync,idx⟩ := half_member hp hX bar ord (by omega) cta low (by omega)
  obtain ⟨v,ev,get,lo,hi,clear⟩ := third_position hp hX sync idx (by omega)
  obtain ⟨u,_,init⟩ := Prologue.Export.initialized hp hX get clear lo hi (by omega)
    (Warp.leader_wins hp hX hc (by decide)) j
  have hb := init_epoch rows hy init
  simp only [loc,cta] at init ⊢
  exact ⟨_,1,⟨_,init⟩,.inl (half_handoff hp hX ⟨hy,hg,cta⟩ len (by omega) low hb phase)⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Mbar

end
end

/-! ## Protocol.KV.Next -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress MbarRow

private theorem site_warp {Q L X g k r l q ok ac sc} (rows : MbarRows Q L X)
    (hg : g < L.threads) (he : X.get (g,k) = some ⟨Ring.site r,.wait l q ok ac sc⟩) :
    g % L.block / 32 = r.warp := by
  have h := rows.place hg he (l := l) rfl
  cases r <;> simp only [StartupAt,PrologueAt,SoftmaxAt,EpilogueAt,DispatchAt,LoaderAt,MmaAt,
    Ring.site,Ring.warp] at * <;> omega

/-- The witness shares exactly the waiter's prefix, including its successful poll counts. -/
theorem next_slot {Q L m X g r l q ok ac sc}
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hn : NextEv L kernel Assumptions.all m X g ⟨Ring.site r,.wait l q ok ac sc⟩) :
    ∃ s : Fin 3, l = r.obj L (g / L.block) s ∧
      q % 2 = (V5.okPolls l (X.tr g) + (match r with
        | .ready => 0 | .empty => 1 - preload Q L (g / L.block) s)) % 2 := by
  obtain ⟨Y,hY,hprefix,he⟩ := hn
  have hg := V5.Frame.lt_of_get hY he
  have hw := site_warp (rows Y hY) hg he
  obtain rfl := at_slot (rows Y hY) hg hw he
  refine ⟨_,rfl,?_⟩
  have hh := wait_parity (rows Y hY) hg he
  cases r <;> dsimp only at hh ⊢ <;> exact hh.trans (by rw [hprefix])

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Reuse -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.SingleTmaRing PTX.MbarRing

private theorem notify_item {Q L m X c s x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hc : c<L.grid)
    (o : Notify.Obj X (Ring.empty.obj L c s) (leader L X c 7) (Ring.empty.obj L c s)
      (1-preload Q L c s))
    (hx : x ∈ Notify.S X (Ring.empty.obj L c s) (leader L X c 7) (Ring.empty.obj L c s)) :
    let S := (decl Q L X c).slot s
    x ∈ SE X S ∧ Notify.it X S.empty S.cm S.empty x.2=note X S x.1 0 x.2 := by
  let S := (decl Q L X c).slot s
  obtain ⟨⟨i,r,record,id,fault,act⟩,pc,sp,cm,obj,target,num⟩ := o.S_rec hx
  obtain ⟨_,_,warp⟩ := leader_warp (X := X) hp hc (by decide : 7<8)
  obtain ⟨_,grp,_⟩ := Mma.Export.commit hp hX hf warp cm
  change sp.mbar=S.empty at obj
  have same : TcCommit.target sp rank0=some S.empty := by
    rw [←obj]; simp [TcCommit.target,grp,rank0]
  have rk := Notify.rank_of cm same
  change Notify.rank X S.empty S.cm S.empty x.2=rank0 at rk
  have eq : Notify.it X S.empty S.cm S.empty x.2=note X S x.1 0 x.2 := by
    unfold Notify.it note
    rw [rk]
    rfl
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩,
    r,List.mem_of_getElem? record,id.trans eq,fault,act⟩,eq⟩
  have bounds := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  change x.2<(X.tr S.cm).length+1 at bounds
  change x.2<useBound X S
  unfold useBound; omega

private theorem peer_guard {Q L m X g c s k pc a sp j} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (hc : c<L.grid) (hg : g<L.threads) (cta : g/L.block=c) (warp : g%L.block/32=6)
    (H : Hyp L kernel Assumptions.all X ((decl Q L X c).slot s) .cta)
    (get : X.get (leader L X c 6,k)=some ⟨pc,.tensorIssue a sp⟩)
    (obj : sp.mbar=Ring.ready.obj L c s)
    (credit : j+1≤V5.okPolls (Ring.empty.obj L c s) ((X.tr (leader L X c 6)).take k)) :
    Relation.TransGen (DepStep L kernel X) (.thread (g,Poll.nth X (Ring.empty.obj L c s) g j),true)
      (.thread (leader L X c 6,k),false) := by
  obtain ⟨hy,cy,wy⟩ := leader_warp (X := X) hp hc (by decide : 6<8)
  have sites : pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412] := by
    cases mbar_use rows hy get (l := Ring.ready.obj L c s) obj with
    | startup _ h | dispatch _ h => cases h
    | prologue h _ | softmax h _ | epilogue h _ | mma h _ => have := h.1; omega
    | loader _ h =>
      cases h with
      | readyCopy pcs _ _ _ => exact pcs
      | readyArrive _ _ _ h => cases h
      | emptyWait _ _ h => obtain ⟨_,h⟩ := h; cases h
  obtain ⟨u,len,num,path⟩ := Loader.Export.copy_peers hp hX hf wy get sites
    (hw := ⟨⟨hy,hg,cy.trans cta.symm⟩,wy.trans warp.symm⟩)
  have ag := poll_count (r := .empty) rows hg warp s u
  have ay := poll_count (r := .empty) rows hy wy s k
  rw [cta] at ag
  rw [cy] at ay
  have cr : j+1≤V5.okPolls (Ring.empty.obj L c s) ((X.tr g).take u) := by
    change V5.pollRound 2374 _=V5.pollRound 2374 _ at num
    change V5.okPolls _ _=visits _ (V5.pollRound 2374 _) s at ag ay
    rwa [ag,num,←ay]
  exact (Relation.TransGen.single (DepStep.of_resumes L (Poll.guard H.spins len cr))).trans path

/-- Every loader lane passes its empty poll before a later reuse notification.
The first recurrent copy transfers this order across the loader warp's election. -/
theorem empty_reuse {Q L m X g c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (hc : c<L.grid) (hg : g<L.threads) (cta : g/L.block=c) (warp : g%L.block/32=6)
    (H : Hyp L kernel Assumptions.all X ((decl Q L X c).slot s) .cta)
    (fit : ((decl Q L X c).slot s).Fits)
    (o : Notify.Obj X (Ring.empty.obj L c s) (leader L X c 7) (Ring.empty.obj L c s)
      (1-preload Q L c s)) :
    let S := (decl Q L X c).slot s
    ∀ x ∈ Notify.S X S.empty S.cm S.empty, ∀ j, j+S.δ≤x.2 →
      Relation.TransGen (DepStep L kernel X) (.thread (g,Poll.nth X S.empty g j),true)
        (Notify.it X S.empty S.cm S.empty x.2,false) := by
  let S := (decl Q L X c).slot s
  dsimp only
  intro x hx j due
  obtain ⟨inS,same⟩ := notify_item hp hX hf hc o hx
  have cm := guardM H inS (Nat.le_refl x.2)
  let b : SingleTmaRing.Kind S := ⟨1,(by decide : 1<8+1)⟩
  obtain ⟨rec,obs⟩ := (ring hX H fit).observes_full (b := x.1) hX.depAcyclic
    (MbarRing.Round.Slot.present_of_guard cm) b
  obtain ⟨⟨_,r,hr,id,_,_,act⟩,_,_⟩ := SF_op H rec
  rcases item_completion H (x := (b,x.2)) (by decide : (1:Nat)≠0) (List.mem_of_getElem? hr) id
      (act (by decide : (1:Nat)≠0))
      with ⟨one,zero,_⟩|⟨_,k,pc,a,sp,which,get,obj,_,credit⟩
  · change j+S.δ≤x.2 at due
    change S.δ=1 at one
    omega
  · have prior := peer_guard hp hX hf rows hc hg cta warp H get obj
      (show j+1≤_ from (Nat.succ_le_succ (Nat.le_sub_of_add_le due)).trans credit)
    change opF X S b x.2=(S.cp,k) at which
    change Relation.TransGen (DepStep L kernel X) _ (.thread (S.cp,k),false) at prior
    rw [←which] at prior
    rw [same]
    exact (((prior.trans_left (issueF hX H rec)).tail (DepStep.of_witness L obs)).tail
      (DepStep.of_resumes L cm)).trans_left (issueE hX H inS)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Wait -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress

@[expose]
def Waiting (L : Launch) (m : Mem0) (X : Execution) (r : Ring) (c : Nat) (s : Fin 3) (g : Nat) :=
  g / L.block = c ∧ ∃ q sc, NextEv L kernel Assumptions.all m X g
    ⟨r.site,.wait (r.obj L c s) q false true sc⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.EmptyTime -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing
open PTX.V5.Domain (commitsTo)

theorem empty_lag {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) (hc : c<L.grid)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y) (s : Fin 3) :
    ∃ τ U, LagN (scheduleV Q L) X (Ring.empty.obj L c s) (1-preload Q L c s) (·=leader L X c 7)
      (Waiting L m X .empty c s) τ U (commitsTo (Ring.empty.obj L c s)) := by
  let pre := Iface.preloadCount Q L c
  let δ := preload Q L c s
  let N := Lib.blocksOf Q L c
  let U := (N+2-s.val)/3
  let y := leader L X c 7
  let l := Ring.empty.obj L c s
  let slot (j : Nat) := Lib.Slots.emptyWait (s.val+3*(j+δ))
  have small := s.isLt
  have atMost : δ≤1 := by unfold δ preload; split <;> decide
  have ⟨hy,cy,wy⟩ := leader_warp (X := X) hp hc (by decide : 7<8)
  change y/L.block=c at cy
  suffices ∃ τ, LagN (scheduleV Q L) X l (1-δ) (·=y) (Waiting L m X .empty c s) τ U
      (commitsTo l) by obtain ⟨τ,h⟩ := this; exact ⟨τ,U,h⟩
  apply Lib.producer_lag _ _ _ _ _ _ slot
  · intro a b le
    change 1000+400*(s.val+3*(a+δ)) ≤ 1000+400*(s.val+3*(b+δ))
    omega
  · rintro g ⟨cta,q,sc,hn⟩
    obtain ⟨bound,clock⟩ := Loader.Export.empty_wait_time hp hf hn
    have hg := hn.lt
    obtain ⟨Y,hY,pref,get⟩ := hn
    obtain ⟨_,_,_,warp,_,pos,_⟩ := wait_info (r := .empty) (rows Y hY) hg get
    have ord := poll_count (r := .empty) (rows Y hY) hg warp s (X.tr g).length
    change V5.okPolls _ ((Y.tr g).take _)=visits _ (V5.pollRound 2374 ((Y.tr g).take _)) s at ord
    change s=MbarRow.slot3
      (Iface.preloadCount Q L (g/L.block)+V5.pollRound 2374 ((Y.tr g).take _)) at pos
    rw [pref,cta] at pos ord
    rw [cta] at clock bound
    let r := pre+V5.pollRound 2374 (X.tr g)
    have atR : s.val=r%3 := congrArg Fin.val pos
    change r<N at bound
    change V5.okPolls l (X.tr g)=visits pre (V5.pollRound 2374 (X.tr g)) s at ord
    have cap : pre≤3 := Nat.min_le_left ..
    have index : s.val+3*(V5.okPolls l (X.tr g)+δ)=r := by
      unfold visits at ord
      change s.val+3*(V5.okPolls l (X.tr g)+(if s.val<pre then 1 else 0))=r
      dsimp [r] at atR ⊢
      split <;> omega
    dsimp only
    change V5.okPolls l (X.tr g)<U+(1-δ) ∧ slot (V5.okPolls l (X.tr g))≤_
    refine ⟨by dsimp [U]; omega,?_⟩
    rw [clock]
    exact le_of_eq (congrArg Lib.Slots.emptyWait index)
  · intro j jU done
    apply Lib.count_of_occurrences (fun k _ => (V5.pollRound 2510 ((X.tr y).take k)-1)/3)
    intro i
    let r := s.val+3*i.val
    have ix := i.isLt
    have bound : r<N := by dsimp [r,U] at *; omega
    have active : r<Lib.blocksOf Q L (y/L.block) := by rw [cy]; exact bound
    have eq : (⟨r%3,by omega⟩ : Fin 3)=s := by apply Fin.ext; dsimp [r]; omega
    have seen : Mma.Export.Issued X y 2546 2510 r ⟨.shared,y/L.block,
        L.sharedBase+Iface.kvEmpty ⟨r%3,by omega⟩⟩ := by
      by_contra miss
      obtain ⟨early,live⟩ := Mma.Export.empty_short hp hX hf words hu hy wy
        (Warp.leader_wins hp hX hc (by decide : 7<8)) active miss
      rcases done with ⟨k,p,ex⟩|behind
      · exact live k p ex
      · change slot (j+(1-δ))≤threadTime (scheduleV Q L) X y at behind
        have order : Lib.Slots.emptyCommit r<slot (j+(1-δ)) := by
          change 1000+400*(r+1)+100+27<1000+400*(s.val+3*(j+(1-δ)+δ))
          dsimp [r]; omega
        exact (early.trans_lt order).not_ge behind
    obtain ⟨k,sp,get,bar,round⟩ := seen
    refine ⟨k,_,get,?_,?_⟩
    · rw [cy,eq] at bar
      simp [commitsTo,bar,l,Ring.obj,Ring.offset]
    · rw [round]
      dsimp [r]; omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Lag -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing
open PTX.MBarrier hiding okPolls

theorem wait_published {Q L m X g c r s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (wait : Waiting L m X r c s g) :
    X.objects (r.obj L c s) ≠ [] := by
  obtain ⟨rfl,q,sc,hn⟩ := wait
  have site : Export.afterInit r.site := by cases r <;> decide
  let j : Fin 12 := ⟨2*s.val+(if r=.empty then 1 else 0),by split <;> omega⟩
  have h := Mbar.next_published hp hX hn site j
  have eq : MbarRow.loc L g (MbarRow.initOffset j)=r.obj L (g/L.block) s := by
    cases r <;> fin_cases s <;> rfl
  rwa [eq] at h

theorem slot_fits {Q L X c s} : ((decl Q L X c).slot s).Fits := by
  change 0 < 8 ∧ 0 < 8192 ∧ 2 * (8 * 8192) ≤ MBarrier.limit
  decide

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Ordinal -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress MbarRow
open PTX.V5.Domain (commitsTo)

/-- An empty-slot notification is behind the ready waiter's next use, even if
the elected producer's trace is longer. Every prior broadcast requires the waiter. -/
theorem commit_before_wait {Q L m X g c s k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (wait : Waiting L m X .ready c s g)
    (he : X.get (leader L X c 7,k)=some ⟨pc,.tc (.commit sp)⟩)
    (obj : sp.mbar=Ring.empty.obj L c s) :
    ((X.tr (leader L X c 7)).take k).countP (commitsTo sp.mbar) <
      V5.okPolls (Ring.ready.obj L c s) (X.tr g) := by
  obtain ⟨rfl,q,sc,hn⟩ := wait
  let c := g/L.block
  let y := leader L X c 7
  have hg := hn.lt
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cta,warp⟩ := leader_warp (X := X) hp hc (by decide : 7<8)
  obtain ⟨Y,hY,pref,evt⟩ := id hn
  obtain ⟨_,_,_,gw,_,_,_⟩ := wait_info (r := .ready) (rows Y hY) hg evt
  have same : SameWarp L g y := ⟨⟨hg,hy,cta.symm⟩,gw.trans warp.symm⟩
  have count := Lib.shuffle_credit hX same hn he
  have operand : RowCert.MbarOf ⟨pc,.tc (.commit sp)⟩ (Ring.empty.obj L c s) := by
    obtain ⟨_,rfl,_⟩ := Mma.Export.commit hp hX (followed X hX) warp he
    exact ⟨0,by rw [←obj]; simp [TcCommit.target]⟩
  obtain bad|⟨_,_,bad⟩|⟨site,_,_⟩ := empty_use (rows X hX) hy he operand
  · cases bad
  · cases bad
  change pc=2546 at site
  subst pc
  have spent := commit_budget hp hX (followed X hX) (rows X hX)
    (fun h => Protocol.Shared.role_bytes hp hX h) he obj
  have producer := Mma.Export.empty_shuffles hp hX (followed X hX) warp he
  have waiter := Mma.Export.poll_shuffles hp hY (followed Y hY) gw evt (by simp) (.inl rfl)
  change ((Y.tr g).take _).countP Execution.isShfl =
    1+V5.pollRound 2462 ((Y.tr g).take _)+(V5.pollRound 2462 ((Y.tr g).take _)-1) at waiter
  rw [pref] at waiter
  have a := poll_count (r := .ready) (rows X hX) hy warp s k
  have b := poll_count (r := .ready) (rows Y hY) hg gw s (X.tr g).length
  change V5.okPolls _ ((X.tr y).take k)=visits 0 (V5.pollRound 2462 ((X.tr y).take k)) s at a
  change V5.okPolls _ ((Y.tr g).take _)=visits 0 (V5.pollRound 2462 ((Y.tr g).take _)) s at b
  rw [pref] at b
  rw [cta] at a
  dsimp only at producer
  change 1+V5.pollRound 2462 ((X.tr y).take k)+(V5.pollRound 2462 ((X.tr y).take k)-1) ≤
    ((X.tr y).take k).countP Execution.isShfl at producer
  change ((X.tr y).take k).countP Execution.isShfl ≤ _ at count
  change _+1 ≤ V5.okPolls (Ring.ready.obj L c s) ((X.tr y).take k) at spent
  rw [a] at spent
  rw [b]
  have rounds : V5.pollRound 2462 ((X.tr y).take k) ≤ V5.pollRound 2462 (X.tr g) := by omega
  apply Nat.lt_of_lt_of_le (Nat.lt_of_succ_le spent)
  unfold visits
  exact Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.add_le_add_left rounds _) _) _)) _

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.KV.Receipts -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.AsyncCopy
open PTX.MBarrier hiding okPolls

/-- Count issued events by their issuing thread in the object's log. The producer
family is injective, so records witnessing the counts of different lanes are disjoint. -/
private theorem receipts {X : Execution} {l : Loc} {n} (lane : Fin n → Nat)
    (hinj : Function.Injective lane) (event : Event → Bool) (record : Record Ref → Bool)
    (ident : EvId → Ref) (issuer : ∀ i, (ident i).issuer = i)
    (receipt : ∀ b k e, X.get (lane b,k) = some e → event e = true →
      ∃ r ∈ X.objects l, r.id = ident (lane b,k) ∧ record r = true) :
    ∑ b, (X.tr (lane b)).countP event ≤ (X.objects l).countP record := by
  let tagged := fun b (r : Record Ref) => record r && (r.id.issuer.1 == lane b)
  have bounds (b) : (X.tr (lane b)).countP event ≤ (X.objects l).countP (tagged b) := by
    apply countP_le_of_records (fun k => ident (lane b,k))
    · intro i j _ _ h
      have := congrArg (fun r : Ref => r.issuer.2) h
      simpa only [issuer] using this
    · intro k hk
      obtain ⟨e,he,hy⟩ := (mem_indicesP_iff _ _ _).mp hk
      obtain ⟨r,hr,hi,hc⟩ := receipt b k e he hy
      exact ⟨r,hr,hi,by simp [tagged,hc,hi,issuer]⟩
  apply (Finset.sum_le_sum fun b _ => bounds b).trans
  apply PairTmaRing.sum_countP_le
  · intro r _ a b ha hb
    simp only [tagged,Bool.and_eq_true,beq_iff_eq] at ha hb
    exact hinj (ha.2.symm.trans hb.2)
  · intro r _ b h
    simp only [tagged,Bool.and_eq_true] at h
    exact h.1

variable {L : Launch} {K : Kernel} {A : List Assumption} {m : Mem0} {X : Execution}
  {S : SingleTmaRing.Slot} {sc : MbarScope} {n : Nat}

theorem arrivals_recorded (hX : Consistent L K A m X) (H : SingleTmaRing.Hyp L K A X S sc)
    (fits : S.Fits) (lane : Fin n → Nat) (hinj : Function.Injective lane) :
    ∑ b, V5.arrivals S.full (X.tr (lane b)) ≤ arrivalUnits (X.objects S.full) := by
  rw [arrivalUnits_eq_length (fun _ hr _ _ _ ha => (SingleTmaRing.arrival_source H hr ha).1),
    ← List.countP_eq_length_filter]
  apply receipts lane hinj (V5.arrivesOn S.full) countedArrive Ref.thread (fun _ => rfl)
  intro b k e he hm
  rcases e with ⟨pc,kind⟩
  cases kind with
  | arrive l tx cnt rel sc =>
    obtain rfl : l = S.full := by simpa [V5.arrivesOn,sourceArrive] using hm
    have act : objectAction X X.async S.full (.thread (lane b,k)) = some (.arrive cnt tx) := by
      simp [objectAction,he]
    obtain ⟨r,hr,hid⟩ := (hX.tma.2.2.1 S.full).2.2 _ _ act
    have ha := ((hX.tma.2.2.1 S.full).2.1 r hr).1
    rw [hid,act] at ha
    exact ⟨r,hr,hid,countedArrive_iff.mpr
      ⟨SingleTmaRing.fault_free hX H fits (.inl rfl) hr,_,_,(Option.some.inj ha).symm⟩⟩
  | _ => simp [V5.arrivesOn,sourceArrive] at hm

theorem copies_recorded (hX : Consistent L K A m X) (H : SingleTmaRing.Hyp L K A X S sc)
    (fits : S.Fits) (lane : Fin n → Nat) (hinj : Function.Injective lane)
    (hall : ¬ Descent.Obl L X .tensor) :
    ∑ b, (X.tr (lane b)).countP (issuesTo S.full) ≤ completedTxCount (X.objects S.full) := by
  classical
  have delivered : ∀ i a sp, X.TensorIssue i a sp →
      ∃ obs, X.tensor i = some obs ∧ obs.effects.notified = true := Classical.not_not.mp hall
  apply receipts lane hinj (issuesTo S.full) _ (fun i => .async i (.notify .load)) (fun _ => rfl)
  rintro b k ⟨pc,kind⟩ he hm
  cases kind with
  | tensorIssue a sp =>
    have hl : sp.mbar = S.full := by simpa [issuesTo] using hm
    obtain ⟨obs,hobs,notified⟩ := delivered _ _ _ ⟨pc,he⟩
    have act : objectAction X X.async S.full (.async (lane b,k) (.notify .load)) =
        some (.completeTx (TensorTransfer.bytes sp.descriptor)) := by
      simp [objectAction,he,hobs,notified,hl]
    obtain ⟨r,hr,hid⟩ := (hX.tma.2.2.1 S.full).2.2 _ _ act
    have ha := ((hX.tma.2.2.1 S.full).2.1 r hr).1
    rw [hid,act] at ha
    refine ⟨r,hr,hid,?_⟩
    rw [(Option.some.inj ha).symm,SingleTmaRing.fault_free hX H fits (.inl rfl) hr]
  | _ => simp [issuesTo] at hm

theorem ready_short (hX : Consistent L K A m X) (H : SingleTmaRing.Hyp L K A X S sc)
    (fits : S.Fits) {st : State}
    (hs : stateBefore (X.objects S.full) (X.objects S.full).length = some st) :
    arrivalUnits (X.objects S.full) = st.phase ∨
      completedTxCount (X.objects S.full) < S.n * (st.phase + 1) := by
  have hc := SingleTmaRing.completions_le hX H fits le_rfl hs
  rw [List.take_length] at hc
  exact (MbarRing.Blocker.tx_short (X.objects_checked hX S.full) H.full_noInval hs
    (PairTmaRing.expected_of_init hX H.full_init H.full_noInval hs)
    (SingleTmaRing.full_expected_bytes H _ fun _ h => h)
    (fun r hr hf n hn => SingleTmaRing.full_uniform H r hr n hn hf) hc
    (SingleTmaRing.full_noIncrement H)).imp_right And.right

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.KvCopyRead -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Lib

/-- Ring slot `σ` of CTA `c`. -/
noncomputable abbrev ringSlot (Q : Params) (L : Launch) (X : Execution) (c : Nat) (σ : Fin 3) :
    SingleTmaRing.Slot := (KV.decl Q L X c).slot σ

/-- **A tensor copy and an MMA operand read of one ring byte are ordered**: the copy is before
the read when its use of the slot is at most the read's (the MMA lane's ready poll observes the
copy's completion), the read before the copy when its use is below (the loader's empty poll
observes the commit that completes the read). -/
theorem copy_read_side {Q L m X ref ref' a b l c₀} {σ₀ : Fin 3} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hw : X.Intent ref a true) (hr : X.Intent ref' b false) (ha : a.Covers l)
    (hb : b.Covers l) (ring : InRing L l) (async : ∀ g k, ref ≠ .thread (g,k))
    (mma : ∃ i b j, ref' = .async i (.mmaRead b j)) (hc₀ : l.cta = c₀)
    (hs₀ : Iface.InSlot L σ₀.val l.addr) :
    (copyUseOf X (ringSlot Q L X c₀ σ₀) ref ≤ readUseOf X (ringSlot Q L X c₀ σ₀) ref' ∧
      ByteCausality L X l ref ref') ∨
    (readUseOf X (ringSlot Q L X c₀ σ₀) ref' < copyUseOf X (ringSlot Q L X c₀ σ₀) ref ∧
      ByteCausality L X l ref' ref) := by
  obtain ⟨gl,kl,pcl,addr,sp,x,y,z,σ,rfl,hcopy,hbar,lcta,lslot,_⟩ :=
    copy_write_facts hp hX hf hw ha async
  obtain ⟨g,k,isB,idx,pc,dst,s,acc,mask,σ',rfl,hread,warp,elected,rcta,rslot,T,n,le,lt,slot,
    bound⟩ := ring_read_facts hp hX hf words hr hb ring mma
  obtain rfl : σ = σ' := Fin.ext (Iface.inSlot_unique σ.isLt σ'.isLt lslot rslot)
  obtain rfl : σ = σ₀ := Fin.ext (Iface.inSlot_unique σ.isLt σ₀.isLt lslot hs₀)
  have hg := V5.Frame.lt_of_get hX hread
  have hgl := V5.Frame.lt_of_get hX hcopy
  obtain ⟨c,hc⟩ : ∃ c, g/L.block = c := ⟨_,rfl⟩
  have hcg : c<L.grid := hc ▸ Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain rfl : c = c₀ := hc.symm.trans (rcta.symm.trans hc₀)
  have heq : Protocol.KV.leader L X c 7 = g := by
    obtain ⟨ev,hev,rest⟩ := elected
    have := Protocol.KV.leader_eq hX hg ⟨ev,(List.take_sublist k _).subset hev,rest⟩
    rwa [warp,hc] at this
  have hlc : gl/L.block = c := lcta.symm.trans (rcta.trans hc)
  have credit := Protocol.KV.read_credit hp hX hf words rows hg warp hc bound le lt slot
    (s := σ)
  subst heq
  rw [hlc] at hbar
  have ring := Protocol.KV.ready_slot hp hX hf rows init hcg σ
  have fits := Protocol.KV.slot_fits (Q := Q) (X := X) (L := L) (c := c) (s := σ)
  have hsame : SameCta L gl (Protocol.KV.leader L X c 7) :=
    ⟨hgl,hg,by rw [hlc,hc]⟩
  have hR : X.TcAsync (Protocol.KV.leader L X c 7,k) := .inl ⟨dst,s,acc,mask,pc,hread⟩
  have ordered := SingleTmaRing.copy_read_order hX fits ring hR credit hcopy hbar
    ⟨a,true,hw,ha⟩ ⟨b,false,hr,hb⟩
  rcases Nat.lt_or_ge (SingleTmaRing.readUse X ((Protocol.KV.decl Q L X c).slot σ)
    (Protocol.KV.leader L X c 7,k)) (SingleTmaRing.copyUse X ((Protocol.KV.decl Q L X c).slot σ)
    (gl,kl)) with h|h
  · exact .inr ⟨h,.direct ⟨.inl ⟨hsame.2.1,hsame.1,hsame.2.2.symm⟩,.direct (ordered.2 h)⟩⟩
  · exact .inl ⟨h,.direct ⟨.inl hsame,.direct (ordered.1 h)⟩⟩

/-- **A tensor copy and an MMA operand read of one ring byte are ordered.** -/
theorem copy_read_ordered {Q L m X ref ref' a b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hw : X.Intent ref a true) (hr : X.Intent ref' b false) (ha : a.Covers l)
    (hb : b.Covers l) (ring : InRing L l) (async : ∀ g k, ref ≠ .thread (g,k))
    (mma : ∃ i b j, ref' = .async i (.mmaRead b j)) :
    ByteCausality L X l ref ref' ∨ ByteCausality L X l ref' ref := by
  obtain ⟨g,k,pc,addr,sp,x,y,z,σ,-,-,-,hc,hs,-⟩ :=
    copy_write_facts hp hX hf hw ha async
  exact (copy_read_side hp hX hf rows init words hw hr ha hb ring async mma hc hs).imp
    (·.2) (·.2)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.KV.Phase -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.SingleTmaRing
open PTX.V5.Domain (commitsTo)
open PTX.MBarrier hiding okPolls

/-- A recorded ready arrival of use past the waiter's ordinal would already have
observed that ordinal's empty notification. This is excluded by the MMA warp count row. -/
theorem ready_phase {L K A m X S sc g} (hX : Consistent L K A m X) (H : Hyp L K A X S sc)
    (fits : S.Fits) (ahead : ∀ {k pc sp}, X.get (S.cm,k) = some ⟨pc,.tc (.commit sp)⟩ →
      sp.mbar = S.empty →
      ((X.tr S.cm).take k).countP (commitsTo S.empty) < V5.okPolls S.full (X.tr g))
    {st : State} (hs : stateBefore (X.objects S.full) (X.objects S.full).length = some st) :
    st.phase ≤ V5.okPolls S.full (X.tr g) + 1 := by
  classical
  let n := V5.okPolls S.full (X.tr g)
  let kinds : Finset (SingleTmaRing.Kind S) := {⟨0,by omega⟩}
  let T := (SF X S).filter (fun x => x.1 ∈ kinds)
  have sub : T ⊆ kinds ×ˢ Finset.range (n+1) := by
    intro x hx
    obtain ⟨hmem,hkind⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_product.mpr ⟨hkind,Finset.mem_range.mpr ?_⟩
    by_contra! hlt
    have hguard := guardP H hmem (by omega : 1 ≤ n+1) hlt
    have hz : x.1.val = 0 := congrArg Fin.val (Finset.mem_singleton.mp hkind)
    rw [kOwner_of_zero hz] at hguard
    have present := MbarRing.Round.Slot.present_of_guard hguard
    obtain ⟨hy,_⟩ := (SingleTmaRing.ring hX H fits).observes_empty hX.depAcyclic
      (a := 0) (n := n) present 0
    obtain ⟨_,⟨_,sp,he,hm,_,hc⟩,_⟩ := SE_op H hy
    have hbad := ahead he hm
    dsimp only [cmE] at hc hbad
    rw [hc] at hbad
    exact Nat.lt_irrefl _ hbad
  have card := Finset.card_le_card sub
  simp only [Finset.card_product,kinds,Finset.card_singleton,Finset.card_range,one_mul] at card
  have units := MbarRing.Round.units_le_of_uses (X.objects_checked hX S.full)
    (fun x : SingleTmaRing.Kind S × Nat => itF X S x.1 x.2) T (i := (X.objects S.full).length)
    (fun k r a tx hk hf ha => (full_count H k r a tx hk hf ha).1)
    (fun k _ r a tx hk hf ha => (full_count H k r a tx hk hf ha).2)
  obtain ⟨pend,acc⟩ := ((X.objects_checked hX S.full).accounted H.full_noInval le_rfl).2 st hs
  have p := PairTmaRing.expected_of_init hX H.full_init H.full_noInval hs
  rw [p,full_noIncrement H] at pend acc
  change st.phase ≤ n + 1
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.KvOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof AsyncCopy Lib

/-- **A copy of a ring slot is a loader copy or a prologue preload**, with its use. -/
private theorem copy_class {Q L m X c g k pc a sp} {σ : Fin 3} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (hcg : c < L.grid) (ring : SingleTmaRing.Hyp L kernel Assumptions.all X
      ((KV.decl Q L X c).slot σ) .cta)
    (he : X.get (g,k) = some ⟨pc,.tensorIssue a sp⟩) (hm : sp.mbar = KV.Ring.ready.obj L c σ) :
    (g = KV.leader L X c 6 ∧ g%L.block/32 = 6 ∧ SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ)
      (g,k) = ((X.tr g).take k).countP (issuesTo sp.mbar)/8 + KV.preload Q L c σ) ∨
    (pc ∈ Iface.preloadSites ∧ 0 < KV.preload Q L c σ ∧
      SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g,k) = 0) := by
  have hy := KV.leader_warp (X := X) hp hcg (by decide : 6 < 8)
  have issue := ring.issue he hm
  have inj := ring.pre_ne
  rcases Lib.tensor_issue_site hX he with pre | wk
  · have pre' : pc ∈ Iface.preloadSites := pre
    have range : 27 ≤ pc ∧ pc < 574 := by
      simp only [Iface.preloadSites,List.mem_cons,List.not_mem_nil,or_false] at pre'
      omega
    obtain ⟨σ',bar,-⟩ := Prologue.Export.preload_dest hp hX he pre
    obtain ⟨-,-,warp,-,-⟩ := rows.prologue.1.copy range.1 range.2 he bar
    rcases issue with ⟨rfl,-⟩ | ⟨hδ,i,eq⟩
    · have e6 : ((KV.decl Q L X c).slot σ).cp = KV.leader L X c 6 := rfl
      rw [e6] at warp
      exact absurd hy.2.2 (by omega)
    · refine .inr ⟨pre',by change KV.preload Q L c σ = 1 at hδ; omega,?_⟩
      unfold SingleTmaRing.copyUse
      split
      · rfl
      · rename_i h
        exact absurd ⟨hδ,i,eq⟩ h
  · have warp := Loader.Export.copy_warp hp hX hf he wk
    rcases issue with ⟨rfl,-⟩ | ⟨hδ,i,eq⟩
    · refine .inl ⟨rfl,warp,?_⟩
      unfold SingleTmaRing.copyUse
      split
      · rename_i h
        obtain ⟨hδ,i,eq⟩ := h
        exact absurd (by rw [← eq]) ((inj hδ).2 i)
      · rw [hm]; rfl
    · have hi : i.val < 8 := i.isLt
      have hw := (KV.leader_warp (X := X) hp hcg (by omega : i.val/4 < 8)).2.2
      have : g = KV.leader L X c (i.val/4) := congrArg Prod.fst eq
      subst this
      omega

/-- **Two tensor copies of one ring byte are the same write or ordered by their uses.** -/
theorem copies_use_order {Q L m X ref ref' a b l c₀} {σ₀ : Fin 3} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (hw : X.Intent ref a true) (hw' : X.Intent ref' b true)
    (ha : a.Covers l) (hb : b.Covers l) (reg : InRing L l) (async : ∀ g k, ref ≠ .thread (g,k))
    (async' : ∀ g k, ref' ≠ .thread (g,k)) (hc₀ : l.cta = c₀)
    (hs₀ : Iface.InSlot L σ₀.val l.addr) :
    (copyUseOf X (ringSlot Q L X c₀ σ₀) ref < copyUseOf X (ringSlot Q L X c₀ σ₀) ref' ∧
      ByteCausality L X l ref ref') ∨
    ref = ref' ∨
    (copyUseOf X (ringSlot Q L X c₀ σ₀) ref' < copyUseOf X (ringSlot Q L X c₀ σ₀) ref ∧
      ByteCausality L X l ref' ref) := by
  obtain ⟨g1,k1,pc1,ad1,sp1,x1,y1,z1,σ,rfl,e1,bar1,cta1,slot1,byte1⟩ :=
    copy_write_facts hp hX hf hw ha async
  obtain ⟨g2,k2,pc2,ad2,sp2,x2,y2,z2,σ',rfl,e2,bar2,cta2,slot2,byte2⟩ :=
    copy_write_facts hp hX hf hw' hb async'
  have hσ : σ' = σ := Fin.ext (Iface.inSlot_unique σ'.isLt σ.isLt slot2 slot1)
  obtain rfl : σ = σ₀ := Fin.ext (Iface.inSlot_unique σ.isLt σ₀.isLt slot1 hs₀)
  have hg1 := V5.Frame.lt_of_get hX e1
  have hg2 := V5.Frame.lt_of_get hX e2
  obtain ⟨c,hc⟩ : ∃ c, g1/L.block = c := ⟨_,rfl⟩
  obtain rfl : c = c₀ := hc.symm.trans (cta1.symm.trans hc₀)
  have hc2 : g2/L.block = c := cta2.symm.trans (cta1.trans hc)
  have hcg : c < L.grid := hc ▸ Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg1)
  rw [hc] at bar1
  rw [hc2,hσ] at bar2
  have ring := KV.ready_slot hp hX hf rows init hcg σ
  have fits := KV.slot_fits (Q := Q) (X := X) (L := L) (c := c) (s := σ)
  have hsc : SameCta L g1 g2 := ⟨hg1,hg2,hc.trans hc2.symm⟩
  have ca : AsyncCovers X (g1,k1) (.write (.load x1 y1 z1)) l := ⟨a,true,hw,ha⟩
  have cb : AsyncCovers X (g2,k2) (.write (.load x2 y2 z2)) l := ⟨b,true,hw',hb⟩
  have hsp : l.space = .shared := reg.1
  have hlc : l.cta = c := cta1.trans hc
  have cover := hcover hp hX hf words rows hu hsp hlc slot1
  have c1 := copy_class hp hX hf rows hcg ring e1 bar1
  have c2 := copy_class hp hX hf rows hcg ring e2 bar2
  rcases Nat.lt_trichotomy (SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g1,k1))
    (SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g2,k2)) with lt | eq | gt
  · exact .inl ⟨lt,.direct ⟨.inl hsc,SingleTmaRing.copies_chain hX ring fits e1 bar1 e2 bar2 lt
      ca cb (cover _)⟩⟩
  · have same : g1 = g2 ∧ k1 = k2 := by
      rcases c1 with ⟨rfl,w1,u1⟩ | ⟨s1,d1,u1⟩ <;> rcases c2 with ⟨h2,w2,u2⟩ | ⟨s2,d2,u2⟩
      · refine ⟨h2.symm,?_⟩
        subst h2
        have b1 : sp1.mbar = Iface.kvReadyLoc L (KV.leader L X c 6/L.block) σ := by
          rw [hc]; exact bar1
        have b2 : sp2.mbar = Iface.kvReadyLoc L (KV.leader L X c 6/L.block) σ := by
          rw [hc]; exact bar2
        exact Loader.Export.copy_same_use hp hX hf words w1 e1 e2 b1 b2 (by omega) byte1 byte2
      · omega
      · omega
      · exact preload_same_use hp hX hf rows e1 e2 s1 s2 (hc.trans hc2.symm) byte1 byte2
    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨-,hk⟩ := Event.mk.inj (Option.some.inj (e1.symm.trans e2))
    obtain ⟨-,rfl⟩ := Kind.tensorIssue.inj hk
    obtain ⟨rfl,rfl,rfl⟩ := TensorCopy.writeLoc_inj byte1 byte2
    exact .inr (.inl rfl)
  · exact .inr (.inr ⟨gt,.direct ⟨.inl ⟨hg2,hg1,hc2.trans hc.symm⟩,SingleTmaRing.copies_chain hX
      ring fits e2 bar2 e1 bar1 gt cb ca (hcover hp hX hf words rows hu hsp hlc slot1 _)⟩⟩)

/-- **Two tensor copies of one ring byte are ordered.** -/
theorem copies_ordered {Q L m X ref ref' a b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (ne : ref ≠ ref') (hw : X.Intent ref a true) (hw' : X.Intent ref' b true)
    (ha : a.Covers l) (hb : b.Covers l) (reg : InRing L l) (async : ∀ g k, ref ≠ .thread (g,k))
    (async' : ∀ g k, ref' ≠ .thread (g,k)) :
    ByteCausality L X l ref ref' ∨ ByteCausality L X l ref' ref := by
  obtain ⟨g,k,pc,addr,sp,x,y,z,σ,-,-,-,hc,hs,-⟩ := copy_write_facts hp hX hf hw ha async
  rcases copies_use_order hp hX hf rows init words hu hw hw' ha hb reg async async' hc hs with
    h | h | h
  · exact .inl h.2
  · exact (ne h).elim
  · exact .inr h.2

/-- **The ring bytes are ordered**: a copy and a read by `copy_read_ordered`, two copies by
`copies_ordered`. -/
theorem kv_ordered {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) : ByteOrdered L X (Iface.InKv L) := by
  rintro e f a b l ⟨ne,we,wf,he,hfe,hw,-⟩ ha hb kv -
  have reg := InRing.of_kv kv
  cases we <;> cases wf
  · simp at hw
  · exact (copy_read_ordered hp hX hf rows init words hfe he hb ha reg
      (kv_async_write hp hX hfe hb kv) (kv_reader hp hX he ha kv.1 kv.2.1 kv.2.2)).symm
  · exact copy_read_ordered hp hX hf rows init words he hfe ha hb reg
      (kv_async_write hp hX he ha kv) (kv_reader hp hX hfe hb kv.1 kv.2.1 kv.2.2)
  · exact copies_ordered hp hX hf rows init words hu ne he hfe ha hb reg
      (kv_async_write hp hX he ha kv) (kv_async_write hp hX hfe hb kv)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.KV.Due -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing

@[expose] def arrivalLane (L : Launch) (c : Nat) (b : Fin 2) :=
  c * L.block + if b = 0 then 0 else 192

@[expose] noncomputable def copyLane (L : Launch) (X : Execution) (c : Nat) (b : Fin 3) :=
  leader L X c (if b = 2 then 6 else b.val)

/-- Number due from each producer for the first n uses. The two preloading
warps supply four copies each, the elected loader supplies all eight on reuse. -/
@[expose] def dueArr (δ n : Nat) (b : Fin 2) := if b = 0 then min δ n else n - δ
@[expose] def dueCp (δ n : Nat) (b : Fin 3) := if b = 2 then 8*(n-δ) else 4 * min δ n

/-- W, P: a producer owes its due events before exit and by its waiter's scheduled time. -/
@[expose]
def Due (Q : Params) (L : Launch) (X : Execution) (g y : Nat) (p : Event → Bool) (n : Nat) :=
  (∀ k pc, X.get (y,k) = some ⟨pc,.exit⟩ → n ≤ (X.tr y).countP p) ∧
    (threadTime (scheduleV Q L) X g ≤ threadTime (scheduleV Q L) X y → n ≤ (X.tr y).countP p)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.BaseOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

/-- An early thread access of a CTA precedes a copy's issue in that CTA through its fence. -/
private theorem early_copy {Q L m X g k h j pc a sp l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads)
    (early : ((X.tr g).take (k+1)).countP (Execution.isBarId 0) ≤ 1)
    (he : X.get (h,j)=some ⟨pc,.tensorIssue a sp⟩) (cta : g/L.block=h/L.block)
    (space : l.space=.shared) (own : l.cta=g/L.block) : ProxyBefore L X (g,k) (h,j) l := by
  obtain ⟨f,jf,fcta,flt,⟨pcf,fence⟩,two,order⟩ := copy_fence hp hX he
  exact early_proxy hp hX hg (V5.Frame.lt_of_get hX he) cta early fcta flt ⟨pcf,fence⟩ two order
    space own (List.getElem?_eq_some_iff.mp fence).1

/-- An early thread access of a CTA precedes an MMA issue in that CTA through its fence. -/
private theorem early_mma {Q L m X g k h j pc dst s acc mask l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (early : ((X.tr g).take (k+1)).countP (Execution.isBarId 0) ≤ 1)
    (he : X.get (h,j)=some ⟨pc,.tc (.mma dst s acc mask)⟩) (cta : g/L.block=h/L.block)
    (space : l.space=.shared) (own : l.cta=g/L.block) : ProxyBefore L X (g,k) (h,j) l := by
  obtain ⟨_,range,_⟩ := Mma.Export.operands_all hp hX hf he
  have hh := V5.Frame.lt_of_get hX he
  have late : 2 ≤ ((X.tr h).take j).countP (Execution.isBarId 1) :=
    Export.after_initialization hp hX he (fun _ => nofun) (by
      simp only [Export.afterInit]
      simp
      omega)
  obtain ⟨g0,uf,fcta,flt,fence,two,order⟩ := fence_after_release hp hX hh
    (List.getElem?_eq_some_iff.mp he).1 (Nat.le_trans (by decide) late)
  exact early_proxy hp hX hg hh cta early fcta flt ⟨_,fence⟩ two order space own
    (List.getElem?_eq_some_iff.mp fence).1

/-- An early thread access of the base word is before a copy's write of the byte. -/
theorem thread_copy {Q L m X g k ref' b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (early : ((X.tr g).take (k+1)).countP (Execution.isBarId 0) ≤ 1)
    (own : l.cta=g/L.block) (hw : X.Intent ref' b true) (hb : b.Covers l)
    (async : ∀ g k, ref' ≠ .thread (g,k)) (space : l.space=.shared) :
    ByteCausality L X l (.thread (g,k)) ref' := by
  obtain ⟨h,j,pc,addr,sp,x,y,z,σ,rfl,e,-,cta,-⟩ := copy_write_facts hp hX hf hw hb async
  exact .direct ⟨⟨b,true,hw,hb⟩,.inl (early_copy hp hX hg early e (own.symm.trans cta) space
    own)⟩

/-- An early thread access of the base word is before an MMA's read of the byte. -/
private theorem thread_mma {Q L m X g k ref' b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hg : g<L.threads) (early : ((X.tr g).take (k+1)).countP (Execution.isBarId 0) ≤ 1)
    (own : l.cta=g/L.block) (hr : X.Intent ref' b false) (hb : b.Covers l) (reg : InRing L l)
    (mma : ∃ i b j, ref' = .async i (.mmaRead b j)) :
    ByteCausality L X l (.thread (g,k)) ref' := by
  obtain ⟨h,j,isB,idx,pc,dst,s,acc,mask,σ,rfl,e,-,-,cta,-⟩ :=
    ring_read_facts hp hX hf words hr hb reg mma
  exact .direct ⟨⟨b,false,hr,hb⟩,.inl (early_mma hp hX hf hg early e (own.symm.trans cta) reg.1
    own)⟩

private theorem store_cta {Q L m X g k a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨11,.wr a bs⟩)
    (cov : a.Covers l) : l.cta=g/L.block := by
  obtain ⟨loc,_⟩ := Startup.Export.alloc_write hp hX he
  have := cov.2.1
  rw [loc] at this
  exact this

private theorem load_cta {Q L m X g k a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨13,.rd a bs⟩)
    (cov : a.Covers l) : l.cta=g/L.block := by
  obtain ⟨loc,_⟩ := Startup.Export.base_address hp hX he
  have := cov.2.1
  rw [loc] at this
  exact this

/-- A write and a read of a base word byte are ordered. -/
private theorem write_read_BaseOrder {Q L m X ref ref' a b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hw : X.Intent ref a true) (hr : X.Intent ref' b false) (ha : a.Covers l)
    (hb : b.Covers l) (base : Iface.InBase L l) :
    ByteCausality L X l ref ref' ∨ ByteCausality L X l ref' ref := by
  have reg := InRing.of_base base
  rcases base_writer hp hX hw ha base.1 base.2.1 base.2.2 with ⟨g,k,bs,rfl,store⟩|async
  · obtain ⟨-,-,zero⟩ := Export.base_store hp hX store
    have hg := V5.Frame.lt_of_get hX store
    have own := store_cta hp hX store ha
    rcases base_reader hp hX hr hb base.1 base.2.2 with ⟨g',k',bs',rfl,load⟩|mma
    · have hg' := V5.Frame.lt_of_get hX load
      obtain ⟨one,-⟩ := Export.base_load hp hX load
      exact .inl (.direct (.inl (Export.startup_before hp hX
        ⟨hg,hg',own.symm.trans (load_cta hp hX load hb)⟩
        (List.getElem?_eq_some_iff.mp load).1 (by omega) (by omega))))
    · exact .inl (thread_mma hp hX hf words hg (by omega) own hr hb reg mma)
  · rcases base_reader hp hX hr hb base.1 base.2.2 with ⟨g',k',bs',rfl,load⟩|mma
    · have hg' := V5.Frame.lt_of_get hX load
      obtain ⟨-,one⟩ := Export.base_load hp hX load
      exact .inr (thread_copy hp hX hf hg' (by omega) (load_cta hp hX load hb) hw ha async
        base.1)
    · exact copy_read_ordered hp hX hf rows init words hw hr ha hb reg async mma

/-- **The allocation's store of the base word is before every copy's write of a byte of it.** -/
theorem alloc_before_copy {Q L m X g k a bs ref' b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (store : X.get (g,k)=some ⟨11,.wr a bs⟩) (ha : a.Covers l) (hw : X.Intent ref' b true)
    (hb : b.Covers l) (async : ∀ g k, ref' ≠ .thread (g,k)) (base : Iface.InBase L l) :
    ByteCausality L X l (.thread (g,k)) ref' := by
  obtain ⟨hk,h0,zero⟩ := Export.base_store hp hX store
  exact thread_copy hp hX hf (V5.Frame.lt_of_get hX store) (by omega) (store_cta hp hX store ha)
    hw hb async base.1

/-- Two writes of a base word byte are ordered. -/
private theorem write_write_BaseOrder {Q L m X ref ref' a b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (ne : ref ≠ ref') (hw : X.Intent ref a true) (hw' : X.Intent ref' b true)
    (ha : a.Covers l) (hb : b.Covers l) (base : Iface.InBase L l) :
    ByteCausality L X l ref ref' ∨ ByteCausality L X l ref' ref := by
  have reg := InRing.of_base base
  rcases base_writer hp hX hw ha base.1 base.2.1 base.2.2 with ⟨g,k,bs,rfl,store⟩|async
  · obtain ⟨hk,h0,zero⟩ := Export.base_store hp hX store
    have hg := V5.Frame.lt_of_get hX store
    have own := store_cta hp hX store ha
    rcases base_writer hp hX hw' hb base.1 base.2.1 base.2.2 with ⟨g',k',bs',rfl,store'⟩|async'
    · exfalso
      obtain ⟨hk',h0',-⟩ := Export.base_store hp hX store'
      have own' := store_cta hp hX store' hb
      have e1 := Nat.div_add_mod g L.block
      have e2 := Nat.div_add_mod g' L.block
      have same : g=g' := by rw [← e1,← e2,h0,h0',own.symm.trans own']
      exact ne (by rw [same,hk,hk'])
    · exact .inl (thread_copy hp hX hf hg (by omega) own hw' hb async' base.1)
  · rcases base_writer hp hX hw' hb base.1 base.2.1 base.2.2 with ⟨g',k',bs',rfl,store'⟩|async'
    · obtain ⟨-,-,zero⟩ := Export.base_store hp hX store'
      exact .inr (thread_copy hp hX hf (V5.Frame.lt_of_get hX store') (by omega)
        (store_cta hp hX store' hb) hw ha async base.1)
    · exact copies_ordered hp hX hf rows init words hu ne hw hw' ha hb reg async async'

/-- **The base word's conflicting accesses are ordered**: the allocation's store is the first
thread's second event, before every load by barrier zero's first instance and before every
copy's issue and MMA's issue through a proxy fence of the CTA; copies and MMA reads of the
bytes in K slot zero are ordered as the ring's. -/
theorem base_ordered {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) : ByteOrdered L X (Iface.InBase L) := by
  rintro e f a b l ⟨ne,we,wf,he,hfe,hw,-⟩ ha hb base -
  cases we <;> cases wf
  · simp at hw
  · exact (write_read_BaseOrder hp hX hf rows init words hfe he hb ha base).symm
  · exact write_read_BaseOrder hp hX hf rows init words he hfe ha hb base
  · exact write_write_BaseOrder hp hX hf rows init words hu ne he hfe ha hb base

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.KV.LoaderDue -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing MbarRow

private theorem ready_round {Q L m X g c s} (hp : Pre Q L m) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hw : Waiting L m X .ready c s g) :
    let r := V5.pollRound 2462 (X.tr g)
    s.val=r%3 ∧ V5.okPolls (Ring.ready.obj L c s) (X.tr g)=r/3 ∧
      r<Lib.blocksOf Q L c ∧ threadTime (scheduleV Q L) X g=Lib.Slots.readyWait r := by
  obtain ⟨rfl,q,sc,hn⟩ := hw
  have ⟨bound,clock⟩ := Mma.Export.wait_time hp hf hn (Or.inl rfl)
  have hg := hn.lt
  obtain ⟨Y,hY,pref,he⟩ := hn
  obtain ⟨_,_,_,warp,_,sEq,_⟩ := wait_info (r := .ready) (rows Y hY) hg he
  have ord := poll_count (r := .ready) (rows Y hY) hg warp s (X.tr g).length
  change s=slot3 (V5.pollRound 2462 ((Y.tr g).take _)) at sEq
  change V5.okPolls _ ((Y.tr g).take _)=visits 0 (V5.pollRound 2462 ((Y.tr g).take _)) s at ord
  rw [pref] at ord sEq
  have pos := congrArg Fin.val sEq
  refine ⟨pos,ord.trans ?_,bound,clock⟩
  unfold visits
  change s.val=_ % 3 at pos
  omega

private theorem block_bounds {pre r : Nat} {s : Fin 3} (lim : pre≤3) (slot : s.val=r%3)
    (j : Nat) (bound : j<r/3+1-(if s.val<pre then 1 else 0)) :
    let u := s.val+3*(j+(if s.val<pre then 1 else 0))
    pre≤u ∧ u≤r ∧ u%3=s.val := by
  dsimp only
  by_cases h : s.val<pre <;> simp only [h,ite_true,ite_false] at bound ⊢ <;> omega

/-- The recurrent arrival lane has issued every block due on this slot if it
exited or its clock has caught up with the waiting MMA lane. -/
theorem loader_arrive_due {Q L m X g c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hw : Waiting L m X .ready c s g) :
    let l := Ring.ready.obj L c s
    Due Q L X g (arrivalLane L c 1) (V5.arrivesOn l)
      (dueArr (preload Q L c s) (V5.okPolls l (X.tr g)+1) 1) := by
  obtain ⟨slot,ord,bound,clock⟩ := ready_round hp hf rows hw
  obtain ⟨rfl,_,_,hn⟩ := hw
  let c := g/L.block
  let y := arrivalLane L c 1
  let r := V5.pollRound 2462 (X.tr g)
  let pre := Iface.preloadCount Q L c
  let δ := if s.val<pre then 1 else 0
  have hg := hn.lt
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have geo : y<L.threads ∧ y/L.block=c ∧ y%L.block/32=6 ∧ laneOf L y=0 := by
    simp only [y,arrivalLane,show (1:Fin 2)≠0 by decide,ite_false,Launch.threads,laneOf,
      hp.block]; omega
  obtain ⟨hy,cta,warp,lane⟩ := geo
  change Due Q L X g y _ _
  rw [ord]
  have count (done : (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨
      threadTime (scheduleV Q L) X g≤threadTime (scheduleV Q L) X y) :
      r/3+1-δ ≤ (X.tr y).countP (V5.arrivesOn (Ring.ready.obj L c s)) := by
    apply Lib.count_of_occurrences (fun k _ => (V5.pollRound 2374 ((X.tr y).take k)+pre-1)/3-δ)
    intro i
    let u := s.val+3*(i.val+δ)
    obtain ⟨lo,hi,us⟩ := block_bounds (pre := pre) (Nat.min_le_left ..) slot i.val i.isLt
    have same : (⟨u%3,by omega⟩ : Fin 3)=s := Fin.ext us
    have observed : Loader.Export.Issued Q L X y 2378 u (fun e =>
        e.kind=.arrive (Iface.kvReadyLoc L (y/L.block) ⟨u%3,by omega⟩) 65536 1 true .cta) := by
      by_contra missing
      obtain ⟨early,live⟩ := Loader.Export.arrival_short hp hX hf words hu hy warp lane
        (cta ▸ lo) (cta ▸ lt_of_le_of_lt hi bound) missing
      rcases done with ⟨k,pc,ex⟩|late
      · exact live k pc ex
      · rw [clock] at late
        change 1000+400*r+100+1≤_ at late
        change _≤1000+400*u+2 at early
        change u≤r at hi
        omega
    obtain ⟨k,e,get,_,kind,num⟩ := observed
    refine ⟨k,e,get,?_,?_⟩
    · rw [cta,same] at kind
      cases e with | mk pc kd =>
        cases kind; simp [V5.arrivesOn,sourceArrive,Ring.obj,Ring.offset,Iface.kvReadyLoc]
    · rw [num,cta]
      change (u-pre+1+pre-1)/3-δ=i.val
      change pre≤u at lo
      dsimp [u] at lo ⊢
      omega
  exact ⟨fun k pc ex => count (.inl ⟨k,pc,ex⟩),fun late => count (.inr late)⟩

private def copyPc (p : Fin 4) (b : Bool) : Nat :=
  [2389,2394,2404,2410][p.val]! + if b then 2 else 0

private def copyIndex (pc : Nat) :=
  [2389,2391,2394,2396,2404,2406,2410,2412].idxOf pc

private theorem copy_index (p : Fin 4) (b : Bool) :
    copyIndex (copyPc p b)=2*p.val+b.toNat := by revert p b; decide

/-- Each selected block contributes eight distinct tensor issues to the ready object. -/
theorem loader_copy_due {Q L m X g c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hw : Waiting L m X .ready c s g) :
    let l := Ring.ready.obj L c s
    Due Q L X g (copyLane L X c 2) (issuesTo l)
      (dueCp (preload Q L c s) (V5.okPolls l (X.tr g)+1) 2) := by
  obtain ⟨slot,ord,bound,clock⟩ := ready_round hp hf rows hw
  obtain ⟨rfl,_,_,hn⟩ := hw
  let c := g/L.block
  let y := copyLane L X c 2
  let r := V5.pollRound 2462 (X.tr g)
  let pre := Iface.preloadCount Q L c
  let δ := if s.val<pre then 1 else 0
  have hg := hn.lt
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cta,warp⟩ := leader_warp (X := X) hp hc (by decide : 6<8)
  change y/L.block=c at cta
  change Due Q L X g y _ _
  rw [ord]
  have count (done : (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨
      threadTime (scheduleV Q L) X g≤threadTime (scheduleV Q L) X y) :
      8*(r/3+1-δ) ≤ (X.tr y).countP (issuesTo (Ring.ready.obj L c s)) := by
    apply Lib.count_of_occurrences (fun k e =>
      8*((V5.pollRound 2374 ((X.tr y).take k)+pre-1)/3-δ)+copyIndex e.pc)
    intro i
    let u := s.val+3*(i.val/8+δ)
    let p : Fin 4 := ⟨i.val%8/2,by omega⟩
    let b := decide (i.val%2=1)
    have ix := i.isLt
    obtain ⟨lo,hi,us⟩ := block_bounds (pre := pre) (Nat.min_le_left ..) slot (i.val/8) (by omega)
    have same : (⟨u%3,by omega⟩ : Fin 3)=s := Fin.ext us
    have observed : Loader.Export.Issued Q L X y (copyPc p b) u (fun e =>
        ∃ sp, e.kind=.tensorIssue Q.kvMap sp ∧ sp.mbar=Iface.kvReadyLoc L (y/L.block)
          ⟨u%3,by omega⟩ ∧ TensorTransfer.bytes sp.descriptor=8192) := by
      by_contra missing
      obtain ⟨early,live⟩ := Loader.Export.copy_short (g := y) hp hX hf words hu hy warp
        (Warp.leader_wins hp hX hc (by decide : 6<8)) (by rw [cta]; exact lo)
        (by rw [cta]; exact lt_of_le_of_lt hi bound) p b missing
      rcases done with ⟨k,pc,ex⟩|late
      · exact live k pc ex
      · rw [clock] at late
        have earlier := (Lib.Slots.kv_ready u p b).2
        change u≤r at hi
        change 1000+400*r+100+1≤_ at late
        change _<1000+400*u+100+1 at earlier
        omega
    obtain ⟨k,e,get,pc,⟨sp,kd,bar,_⟩,num⟩ := observed
    refine ⟨k,e,get,?_,?_⟩
    · rw [cta,same] at bar
      simp [issuesTo,kd,bar,Iface.kvReadyLoc,Ring.obj,Ring.offset]
    · rw [num,cta,pc,copy_index]
      change 8*((u-pre+1+pre-1)/3-δ)+(2*(i.val%8/2)+b.toNat)=i.val
      change pre≤u at lo
      dsimp [u,b] at lo ⊢
      by_cases h : i.val%2=1 <;> simp [h,Bool.toNat] <;> omega
  exact ⟨fun k pc ex => count (.inl ⟨k,pc,ex⟩),fun late => count (.inr late)⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.BaseZero -/

section

public section

/-! # The word read at pc 13 is zero

The CTA's thread 0 stores the allocation's column, which is 0, before the first barrier 0, and
every thread reads it after. No byte of the word is read from the initial memory (`Hidden`, the
store precedes the read), nor from an asynchronous copy (which follows the read, `NoFuture`), so
each byte is read from a store of the word, the allocation's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- **`Iface.BaseRead`**: the shared word read at pc 13 holds 32 zero bits. -/
theorem base_read {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Iface.BaseRead L X := by
  intro g k a bs he hloc hsize
  have hg := V5.Frame.lt_of_get hX he
  have hb : L.block = 256 := hp.block
  obtain ⟨one,one'⟩ := Export.base_load hp hX he
  obtain ⟨a0,bs0,store⟩ := Export.base_stored hp hX hf he (by omega)
  obtain ⟨-,-,zero⟩ := Export.base_store hp hX store
  obtain ⟨loc0,size0,val0⟩ := Export.base_value hp hX store
  have cta : ((g/L.block)*L.block + 0*32)/L.block = g/L.block := by
    rw [hb]; omega
  have hrd : X.MemReads (.thread (g,k)) a bs := Or.inl ⟨13,he⟩
  have hlen : bs.length = a.size := (hX.rf _ a bs hrd).1
  change bs = (b32 0).toBytes.map some
  apply List.ext_getElem?
  intro j
  by_cases hj : j < a.size
  swap
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
      rw [List.length_map]; have : (b32 0).toBytes.length = 4 := rfl; omega)]
  have cov := Acc.covers_at hj
  have hl : (a.loc.at j).space = .shared ∧ L.sharedBase ≤ (a.loc.at j).addr ∧
      (a.loc.at j).addr < L.sharedBase + 4 ∧ (a.loc.at j).cta = g/L.block := by
    simp only [Loc.at, hloc]
    exact ⟨trivial,by omega,by omega,trivial⟩
  obtain ⟨sp,lo,hi,own⟩ := hl
  have cov0 : a0.Covers (a.loc.at j) := by
    unfold Acc.Covers at cov ⊢
    simp only [loc0,size0,cta,hloc,Loc.at] at cov ⊢
    rw [hsize] at cov
    exact cov
  have bc := Export.startup_before hp hX ⟨V5.Frame.lt_of_get hX store,hg,by rw [cta]⟩
    (List.getElem?_eq_some_iff.mp he).1 (by rw [zero,one]; decide) (by rw [zero]; omega)
  have hH := hX.hidden _ a bs j (.thread ((g/L.block)*L.block + 0*32,1)) a0 bs0 hrd hj
    (Or.inl ⟨11,store⟩) cov0 (.direct (.inl bc))
  have hrf := (hX.rf _ a bs hrd).2 j hj
  rcases hsrc : X.rf (.thread (g,k)) j with _|w
  · rw [hsrc] at hH
    exact hH.elim
  rw [hsrc] at hrf
  obtain ⟨a',bs',hmw,hcv,hval⟩ := hrf
  rcases base_writer hp hX hmw.intent hcv sp lo hi with ⟨g',k',bs'',rfl,store'⟩|async
  · obtain ⟨loc',-,val'⟩ := Export.base_value hp hX store'
    obtain rfl : bs'' = bs' := by
      rcases hmw with ⟨pc0,h0⟩|⟨old,pc0,h0⟩ <;> rw [store'] at h0 <;> cases h0
      rfl
    rw [hval,val',List.getElem?_map]
    simp only [wbyte,loc',hloc,Loc.at]
    rw [Nat.add_sub_cancel_left]
    have h4 : (b32 0).toBytes.length = 4 := rfl
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  · exact (hX.noFuture _ a bs j w hrd hj hsrc
      (thread_copy hp hX hf hg (by omega) own hmw.intent hcv async sp)).elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.KV.PreloadDue -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.V5.Progress PTX.MbarRing

private theorem published {Q L m X g y c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hw : Waiting L m X .ready c s g)
    (cta : y/L.block=c) (low : y%L.block<128) :
    ∃ k, X.get (y,k)=some ⟨573,.bar 1 none .sync⟩ := by
  obtain ⟨rfl,_,_,⟨Y,hY,pref,get⟩⟩ := hw
  have phase := Export.after_initialization hp hY get (by simp)
    (by decide : Export.afterInit 2462=true)
  rw [pref] at phase
  obtain ⟨k,ev,_⟩ := Mbar.data_published hp hX phase cta low
  exact ⟨k,ev⟩

theorem preload_arrive_due {Q L m X g c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : Waiting L m X .ready c s g) :
    let l := Ring.ready.obj L c s
    Due Q L X g (arrivalLane L c 0) (V5.arrivesOn l)
      (dueArr (preload Q L c s) (V5.okPolls l (X.tr g)+1) 0) := by
  let y := arrivalLane L c 0
  have cta : y/L.block=c := by simp [y,arrivalLane,hp.block]
  have tid : y%L.block=0 := by simp [y,arrivalLane,hp.block]
  by_cases active : s.val<Iface.preloadCount Q L c
  · obtain ⟨k,get⟩ := published hp hX hw cta (by omega)
    obtain ⟨j,e,seen,kd⟩ := Prologue.Export.preload_arrived hp hX hf get (by rw [tid])
      s (by rwa [cta])
    rw [cta] at kd
    have pos : 0<(X.tr y).countP (V5.arrivesOn (Ring.ready.obj L c s)) :=
      List.countP_pos_iff.mpr ⟨e,List.mem_of_getElem? seen,by
        cases e with | mk pc val => cases kd; simp [V5.arrivesOn,sourceArrive,Iface.kvReadyLoc,
          Ring.obj,Ring.offset]⟩
    have full := Nat.succ_le_of_lt pos
    simpa [Due,dueArr,preload,active,y] using
      (show (∀ k pc, X.get (y,k)=some ⟨pc,.exit⟩ → 1≤_) ∧ (_ → 1≤_)
        from ⟨fun _ _ _ => full,fun _ => full⟩)
  · simp [Due,dueArr,preload,active]

theorem preload_copy_due {Q L m X g c s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : Waiting L m X .ready c s g) (b : Fin 3) (pro : b≠2) :
    let l := Ring.ready.obj L c s
    Due Q L X g (copyLane L X c b) (issuesTo l)
      (dueCp (preload Q L c s) (V5.okPolls l (X.tr g)+1) b) := by
  have hg := hw.2.choose_spec.choose_spec.lt
  have cEq := hw.1
  have hc : c<L.grid := by
    rw [←cEq]; exact Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  let y := leader L X c b.val
  have warp : b.val<2 := by omega
  obtain ⟨_,cta,geo⟩ := leader_warp (X := X) hp hc (show b.val<8 by omega)
  have low : y%L.block<64 := by change y%L.block/32=b.val at geo; omega
  by_cases active : s.val<Iface.preloadCount Q L c
  · obtain ⟨k,get⟩ := published hp hX hw cta (by omega)
    have full : 4≤(X.tr y).countP (issuesTo (Ring.ready.obj L c s)) := by
      apply Lib.count_of_occurrences (fun _ e => (MbarRow.preloadCopies s).idxOf e.pc)
      intro i
      obtain ⟨j,e,seen,pc,_,sp,kd,bar,_⟩ := Prologue.Export.preload_copied hp hX hf get
        (by omega) (Warp.leader_wins hp hX hc (by omega)) s (by rwa [cta]) i
      rw [cta] at bar
      refine ⟨j,e,seen,by simp [issuesTo,kd,bar,Iface.kvReadyLoc,Ring.obj,Ring.offset],?_⟩
      rw [pc]
      exact (by decide : ∀ s (i : Fin 4), (MbarRow.preloadCopies s).idxOf
        ((MbarRow.preloadCopies s).getD i 0)=i.val) s i
    simpa [Due,dueCp,preload,active,copyLane,pro,y] using
      (show (∀ k pc, X.get (y,k)=some ⟨pc,.exit⟩ → 4≤_) ∧ (_ → 4≤_)
        from ⟨fun _ _ _ => full,fun _ => full⟩)
  · simp [Due,dueCp,preload,active,pro]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV

end
end

/-! ## Protocol.Shared.ScratchEqual -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

/-- **The scratch stores of one warp in one round are equal**: two stores of pc 2250 by lanes of
one warp, at one barrier-zero ordinal after the same number of optional rendezvous, write the same
bytes (every lane stores the minimum the warp's butterfly computed). -/
@[expose] def WarpStoresEqual (L : Launch) (X : Execution) : Prop :=
  ∀ {h u t v dst ys acc zs}, X.get (h,u)=some ⟨2250,.wr dst ys⟩ →
    X.get (t,v)=some ⟨2250,.wr acc zs⟩ → h/L.block=t/L.block → h%L.block/32=t%L.block/32 →
    h%L.block<128 → barOrdinal X h u=barOrdinal X t v →
    ((X.tr h).take u).countP (fun e => e.pc==2326)=((X.tr t).take v).countP (fun e => e.pc==2326) →
    ys=zs

/-- Two stores of one warp at one ordinal are equal once the rounds below it agree. -/
theorem stores_equal {Q L m X h u t v dst ys acc zs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (equal : WarpStoresEqual L X)
    (agree : ∀ n<barOrdinal X h u, StoreAgree L X n) (one : X.get (h,u)=some ⟨2250,.wr dst ys⟩)
    (two : X.get (t,v)=some ⟨2250,.wr acc zs⟩) (cta : h/L.block=t/L.block)
    (warp : h%L.block/32=t%L.block/32) (ord : barOrdinal X h u=barOrdinal X t v) : ys=zs := by
  have lh := data_site hp hX one (by simp) (by dsimp; decide) (by dsimp; decide)
  have lt := data_site hp hX two (by simp) (by dsimp; decide) (by dsimp; decide)
  have uni := rescale_agree_by hp hX hf agree one (by simp) rfl rfl lh
  have visits := visits_equal hp hX one two cta.symm lt ord.symm
    (fun h' ch lh' n' lt' => uni h' h ch lh' rfl lh n' lt')
  exact equal one two cta warp lh ord visits.symm

/-- **Every round's stores agree**, by induction on the barrier-zero ordinal: the lanes agree on the
optional rendezvous below the ordinal (`rescale_agree_by`, from the agreement of the earlier
rounds), so two stores of one word have equal bytes. -/
theorem store_agree {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (equal : WarpStoresEqual L X) (n : Nat) : StoreAgree L X n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h u t v dst ys acc zs l one two oh ot ne hit hit' _ _ _
    have lh := data_site hp hX one (by simp) (by dsimp; decide) (by dsimp; decide)
    have lt := data_site hp hX two (by simp) (by dsimp; decide) (by dsimp; decide)
    obtain ⟨wl,ws⟩ := scratch_store hp hX one
    obtain ⟨wl',ws'⟩ := scratch_store hp hX two
    obtain ⟨_,c1,lo1,hi1⟩ := hit
    obtain ⟨_,c2,lo2,hi2⟩ := hit'
    rw [wl] at c1 lo1 hi1
    rw [wl'] at c2 lo2 hi2
    rw [ws] at hi1
    rw [ws'] at hi2
    dsimp only at c1 c2 lo1 lo2 hi1 hi2
    exact stores_equal hp hX hf equal (fun m lt' => ih m (by omega)) one two (c1.symm.trans c2)
      (by omega) (oh.trans ot.symm)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchButterfly -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX Softmax.Export

/-- The operands of stage `k` of the minimum butterfly agree between the lanes of one warp that
agree modulo `16 >> k`, at one shuffle ordinal. -/
@[expose] def StageAgree (L : Launch) (X : Execution) (k : Nat) : Prop :=
  ∀ {g j a r g' j' a' r'}, Stage X k g j a r → Stage X k g' j' a' r' → g%L.block<128 →
    g-g%32=g'-g'%32 → g%32%(16>>>k)=g'%32%(16>>>k) →
    ((X.tr g).take j).countP Execution.isShfl=((X.tr g').take j').countP Execution.isShfl → a=a'

private theorem lane_split : ∀ k<4, ∀ l<32, ∀ l'<32, l%(16>>>(k+1))=l'%(16>>>(k+1)) →
    l%(16>>>k)=l'%(16>>>k) ∨ l%(16>>>k)=(l' ^^^ 8>>>k)%(16>>>k) := by decide +kernel

private theorem lane_flip : ∀ k<4, ∀ l<32, ∀ l'<32, l%(16>>>k)=l'%(16>>>k) →
    (l ^^^ 8>>>k)%(16>>>k)=(l' ^^^ 8>>>k)%(16>>>k) := by decide +kernel

private theorem lane_back : ∀ k<4, ∀ l<32, ∀ l'<32, l%(16>>>k)=(l' ^^^ 8>>>k)%(16>>>k) →
    (l ^^^ 8>>>k)%(16>>>k)=l'%(16>>>k) := by decide +kernel

private theorem partner_lane {g k : Nat} :
    (g-g%32+(g%32 ^^^ 8>>>k))%32=g%32 ^^^ 8>>>k ∧
      (g-g%32+(g%32 ^^^ 8>>>k))-(g-g%32+(g%32 ^^^ 8>>>k))%32=g-g%32 := by
  have small : 8>>>k<32 := by
    have : 8>>>k≤8 := Nat.shiftRight_le _ _
    omega
  have : g%32 ^^^ 8>>>k<32 := Nat.xor_lt_two_pow (n:=5) (by omega) small
  omega

/-- The minimum a stage computes agrees between lanes that agree modulo half the stage's
period, given that the stage's operands agree modulo the period. -/
private theorem min_agree {L : Launch} {X : Execution} {Q m} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {k : Nat} (hk : k<4)
    (ih : StageAgree L X k) {g u a r g' u' a' r'} (s1 : Stage X k g u a r)
    (s2 : Stage X k g' u' a' r') (low : g%L.block<128) (warp : g-g%32=g'-g'%32)
    (lanes : g%32%(8>>>k)=g'%32%(8>>>k))
    (cn : ((X.tr g).take u).countP Execution.isShfl=
      ((X.tr g').take u').countP Execution.isShfl) :
    Lib.minWord a r=Lib.minWord a' r' := by
  have hb : L.block=256 := hp.block
  have low' : g'%L.block<128 := by rw [hb] at low ⊢; omega
  obtain ⟨jp,rp,stp,cntp,lowp⟩ := stage_partner hp hX hf (by omega) low s1
  obtain ⟨jp',rp',stp',cntp',lowp'⟩ := stage_partner hp hX hf (by omega) low' s2
  obtain ⟨pl,pw⟩ := partner_lane (g := g) (k := k)
  obtain ⟨pl',pw'⟩ := partner_lane (g := g') (k := k)
  have l1 : g%32<32 := Nat.mod_lt _ (by decide)
  have l2 : g'%32<32 := Nat.mod_lt _ (by decide)
  have sh : 16>>>(k+1)=8>>>k := by interval_cases k <;> rfl
  have cnp : ((X.tr (g-g%32+(g%32 ^^^ 8>>>k))).take jp).countP Execution.isShfl=
      ((X.tr (g'-g'%32+(g'%32 ^^^ 8>>>k))).take jp').countP Execution.isShfl := by
    rw [cntp,cntp',cn]
  rcases lane_split k hk _ l1 _ l2 (by rw [sh]; exact lanes) with same|cross
  · have e1 := ih s1 s2 low warp same cn
    have e2 := ih stp stp' lowp (by omega)
      (by rw [pl,pl']; exact lane_flip k hk _ l1 _ l2 same) cnp
    rw [e1,e2]
  · have e1 := ih s1 stp' low (by omega) (by rw [pl']; exact cross) (by rw [cntp',cn])
    have e2 := ih stp s2 lowp (by omega)
      (by rw [pl]; exact lane_back k hk _ l1 _ l2 cross) (by rw [cntp,cn])
    rw [e1,e2,minWord_comm]

private theorem step_agree {L : Launch} {X : Execution} {Q m} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {k : Nat} (hk : k<3)
    (ih : StageAgree L X k) : StageAgree L X (k+1) := by
  intro g j a r g' j' a' r' s1 s2 low warp lanes cnt
  obtain ⟨u,a1,r1,rfl,st1,ha⟩ := stage_back hp hX hk s1
  obtain ⟨u',a1',r1',rfl,st1',ha'⟩ := stage_back hp hX hk s2
  obtain ⟨⟨ok1,get1⟩,⟨ok2,get2⟩⟩ := And.intro st1 st1'
  rw [count_succ get1,count_succ get2] at cnt
  simp only [Execution.isShfl,ite_true,Nat.add_right_cancel_iff] at cnt
  have sh : 16>>>(k+1)=8>>>k := by interval_cases k <;> rfl
  rw [sh] at lanes
  rw [ha,ha']
  exact min_agree hp hX hf (by omega) ih st1 st1' low warp lanes cnt

/-- Every stage's operands agree, from the first stage's. -/
theorem stage_agree {L : Launch} {X : Execution} {Q m} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (alpha : StageAgree L X 0) : ∀ k, k≤3 → StageAgree L X k := by
  intro k
  induction k with
  | zero => exact fun _ => alpha
  | succ k ih => exact fun hk => step_agree hp hX hf (by omega) (ih (by omega))

/-- **The stores of one warp in one round are equal**, from the agreement of the first stage's
operands between the two halves of the warp. -/
theorem warp_stores_equal {L : Launch} {X : Execution} {Q m} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (alpha : StageAgree L X 0) : WarpStoresEqual L X := by
  intro h u t v dst ys acc zs one two cta warp lane ord visits
  have hb : L.block=256 := hp.block
  obtain ⟨u3,a1,r1,rfl,st1,hys⟩ := store_back hp hX one
  obtain ⟨v3,a1',r1',rfl,st1',hzs⟩ := store_back hp hX two
  obtain ⟨⟨ok1,get1⟩,⟨ok2,get2⟩⟩ := And.intro st1 st1'
  obtain ⟨r,mr,cr⟩ := store_round hp hX one
  obtain ⟨r',mr',cr'⟩ := store_round hp hX two
  have phys := physical_bar hp hX one (fun _ => nofun) (by show 574<2250; decide)
    (by show 2250<2331; decide)
  have phys' := physical_bar hp hX two (fun _ => nofun) (by show 574<2250; decide)
    (by show 2250<2331; decide)
  have same : mandatory ((X.tr h).take (u3+1))=mandatory ((X.tr t).take (v3+1)) := by
    change ((X.tr h).take (u3+1)).countP (Execution.isBarId 0)=_ at phys
    change ((X.tr t).take (v3+1)).countP (Execution.isBarId 0)=_ at phys'
    unfold barOrdinal at ord
    rw [cta] at phys
    omega
  have rr : r=r' := by omega
  subst rr
  have cn : ((X.tr h).take u3).countP Execution.isShfl=
      ((X.tr t).take v3).countP Execution.isShfl := by
    have c1 := count_succ get1
    have c2 := count_succ get2
    simp only [Execution.isShfl,ite_true] at c1 c2
    rw [cta] at cr
    omega
  have low : h%L.block<128 := lane
  have wp : h-h%32=t-t%32 := by
    have c := cta
    have w := warp
    rw [hb] at c w
    omega
  have sa : StageAgree L X 3 := stage_agree hp hX hf alpha 3 (le_refl _)
  rw [hys,hzs,min_agree hp hX hf (k := 3) (by omega) sa st1 st1' low wp
    (by show h%32%1=t%32%1; omega) cn]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchOrdered -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem ord_bar {X : Execution} {h i pc c md}
    (get : X.get (h,i)=some ⟨pc,.bar 0 c md⟩) : barOrdinal X h (i+1)=barOrdinal X h i+1 := by
  unfold barOrdinal
  rw [List.take_add_one,show (X.tr h)[i]?=_ from get,List.countP_append]
  rfl

/-- A softmax store and the scratch load of the next sync: the round of the store precedes
the load, or the load's round precedes the store, never the same round's later store. -/
private theorem round_pair {Q L m X h u g k dst ys a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ n, StoreAgree L X n) (store : X.get (h,u)=some ⟨2250,.wr dst ys⟩)
    (read : X.get (g,k)=some ⟨2252,.rd a bs⟩) (cta : h/L.block=g/L.block) :
    baseCausality L X (h,u) (g,k) ∨ baseCausality L X (g,k) (h,u) := by
  have lh := Softmax.Export.data_site hp hX store (by simp) (by dsimp; decide) (by dsimp; decide)
  have lg := Softmax.Export.data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
  rcases Nat.lt_trichotomy (barOrdinal X h u) (barOrdinal X g k) with lt|eq|gt
  · exact .inl (round_before hp hX store read (by simp) rfl rfl (by simp [Execution.isBarId])
      lh lg cta lt)
  · exfalso
    obtain ⟨j,rfl,sync⟩ := Softmax.Export.read_sync hp hX read
    have step := ord_bar (X := X) sync
    have uni := rescale_agree_by hp hX hf (fun m _ => agree m) sync (by simp) rfl rfl lg
    have pub := scratch_next_publication hp hX hf read
      (fun h' ch lh' n' lt' => uni h' g ch lh' rfl lg n' lt')
    have below : barOrdinal X g j<barOrdinal X h u := by omega
    obtain ⟨i,p,c,md,ilt,eh,ord⟩ := BarOrder.nth_bar (X:=X) (g:=h) (f:=u) (q:=barOrdinal X g j)
      (id:=0) below
    obtain ⟨rfl,-⟩ := Lib.recorded_bar hX hp.block eh
    have two := pub h i p c cta lh eh ord
    subst two
    obtain ⟨j',lo,hi,mid⟩ := Softmax.Export.scratch_separated hp hX (show X.IsBarrier (h,i) 0 c 2251
      from eh) ilt store
    have e1 := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr h) (show i+1≤j' by omega)
    have e2 := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr h) (show j'+1≤u by omega)
    have e3 := ord_bar (X := X) (show X.get (h,j')=some ⟨2241,.bar 0 (some 128) .sync⟩ from mid)
    have e4 := ord_bar (X := X) eh
    change barOrdinal X h (i+1)≤barOrdinal X h j' at e1
    change barOrdinal X h (j'+1)≤barOrdinal X h u at e2
    have e5 : barOrdinal X h i=barOrdinal X g j := ord
    omega
  · exact .inr (round_before hp hX read store (by simp) rfl rfl (by simp [Execution.isBarId])
      lg lh cta.symm gt)

/-- A store of a publication generation precedes each event with more barrier-1 events before it. -/
private theorem phase_before {Q L m X h u g k pw p dst ys ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (store : X.get (h,u)=some ⟨pw,.wr dst ys⟩) (ph : Export.publishedAt pw=some p)
    (later : X.get (g,k)=some ev) (cta : h/L.block=g/L.block)
    (lt : p<((X.tr g).take k).countP (Execution.isBarId 1)) :
    baseCausality L X (h,u) (g,k) := by
  apply publication_handoff hp hX h g u k ⟨lt_of_get hX store,lt_of_get hX later,cta⟩
    (List.getElem?_eq_some_iff.mp later).1
  change ((X.tr h).take (u+1)).countP _<((X.tr g).take k).countP _
  rw [List.take_add_one,show (X.tr h)[u]?=_ from store,List.countP_append,
    Export.publication_store hp hX store ph]
  exact lt

/-- A count-pair or scratch store and a load of the same word are ordered. -/
private theorem write_read_ScratchOrdered {Q L m X h u g k pw pr dst ys a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ n, StoreAgree L X n) (store : X.get (h,u)=some ⟨pw,.wr dst ys⟩)
    (hw : pw=571 ∨ pw=2250) (read : X.get (g,k)=some ⟨pr,.rd a bs⟩)
    (hr : pr=2252 ∨ pr=2345 ∨ pr=2423) (cta : h/L.block=g/L.block) :
    baseCausality L X (h,u) (g,k) ∨ baseCausality L X (g,k) (h,u) := by
  rcases hw with rfl|rfl
  · rcases hr with rfl|rfl|rfl
    · refine .inl (phase_before hp hX store (p:=0) rfl read cta ?_)
      have := Export.after_initialization hp hX read (fun _ => nofun) (by simp [Export.afterInit])
      omega
    · exact .inl (publish_before_read hp hX store (.inr rfl) read (.inr (.inl rfl)) cta)
    · exact .inl (publish_before_read hp hX store (.inr rfl) read (.inr (.inr rfl)) cta)
  · rcases hr with rfl|rfl|rfl
    · exact round_pair hp hX hf agree store read cta
    all_goals
      have phase := Export.publication_read hp hX read (by simp)
      by_cases one : ((X.tr g).take k).countP (Execution.isBarId 1)=1
      · exact .inr (first_read_before_reuse hp hX read one store (.inl rfl) cta.symm)
      · exact .inl (phase_before hp hX store (p:=2) rfl read cta (by omega))

private theorem same_bytes {L m X h u t v dst ys acc zs pc pc'}
    (hX : Consistent L kernel Assumptions.all m X) (one : X.get (h,u)=some ⟨pc,.wr dst ys⟩)
    (two : X.get (t,v)=some ⟨pc',.wr acc zs⟩) (fp : dst.SameFootprint acc) (eq : ys=zs) :
    SameValueWrites X (.thread (h,u)) (.thread (t,v)) dst acc := by
  refine ⟨.inr (.inl ⟨_,⟨_,one⟩,rfl⟩),.inr (.inl ⟨_,⟨_,two⟩,rfl⟩),fp,fun bs bs' w1 w2 => ?_⟩
  rcases Lib.write_kinds hX w1 with ⟨i,p1,hi,g1⟩|⟨_,_,_,_,_,_,hi,_⟩
  swap
  · cases hi
  rcases Lib.write_kinds hX w2 with ⟨j,p2,hj,g2⟩|⟨_,_,_,_,_,_,hj,_⟩
  swap
  · cases hj
  cases hi
  cases hj
  obtain ⟨-,k1⟩ := Event.mk.inj (Option.some.inj (one.symm.trans g1))
  obtain ⟨-,k2⟩ := Event.mk.inj (Option.some.inj (two.symm.trans g2))
  rw [← (Kind.wr.inj k1).2,← (Kind.wr.inj k2).2,eq]

/-- Two stores of different lanes at one scratch word are ordered, or write the same bytes. -/
private theorem write_write_ScratchOrdered {Q L m X h u t v pw pt dst ys acc zs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    (one : X.get (h,u)=some ⟨pw,.wr dst ys⟩) (hw : pw=571 ∨ pw=2250)
    (two : X.get (t,v)=some ⟨pt,.wr acc zs⟩) (ht : pt=571 ∨ pt=2250) (fp : dst.SameFootprint acc)
    (hit : dst.Covers l) (hit' : acc.Covers l) (cta : h/L.block=t/L.block) :
    baseCausality L X (h,u) (t,v) ∨ baseCausality L X (t,v) (h,u) ∨
      SameValueWrites X (.thread (h,u)) (.thread (t,v)) dst acc := by
  rcases hw with rfl|rfl <;> rcases ht with rfl|rfl
  · right; right
    obtain ⟨j,_,_,wl,val⟩ := Prologue.Export.pair_bytes hp hX one
    obtain ⟨j',_,_,wl',val'⟩ := Prologue.Export.pair_bytes hp hX two
    have loc := fp.1
    rw [wl,wl'] at loc
    obtain ⟨-,c,addr⟩ := Loc.mk.inj loc
    have same : j=j' := Fin.ext (by omega)
    subst same
    rw [cta] at val
    exact same_bytes hX one two fp (val.trans val'.symm)
  · exact .inl (pair_before_scratch hp hX one two cta)
  · exact .inr (.inl (pair_before_scratch hp hX two one cta.symm))
  · have lh := Softmax.Export.data_site hp hX one (by simp) (by dsimp; decide) (by dsimp; decide)
    have lt := Softmax.Export.data_site hp hX two (by simp) (by dsimp; decide) (by dsimp; decide)
    rcases Nat.lt_trichotomy (barOrdinal X h u) (barOrdinal X t v) with lo|eq|gt
    · exact .inl (round_before hp hX one two (by simp) rfl rfl (by simp [Execution.isBarId])
        lh lt cta lo)
    · right; right
      obtain ⟨wl,ws⟩ := Softmax.Export.scratch_store hp hX one
      obtain ⟨wl',ws'⟩ := Softmax.Export.scratch_store hp hX two
      obtain ⟨_,c1,lo1,hi1⟩ := hit
      obtain ⟨_,c2,lo2,hi2⟩ := hit'
      rw [wl] at lo1 hi1
      rw [wl'] at lo2 hi2
      rw [ws] at hi1
      rw [ws'] at hi2
      dsimp only at lo1 lo2 hi1 hi2
      exact same_bytes hX one two fp (stores_equal hp hX hf equal (fun n _ => agree n) one two cta
        (by omega) eq)
    · exact .inr (.inl (round_before hp hX two one (by simp) rfl rfl (by simp [Execution.isBarId])
        lt lh cta.symm gt))

private theorem thread_access {X : Execution} {g k a w}
    (h : (w=true ∧ ∃ pc bs, X.get (g,k)=some ⟨pc,.wr a bs⟩ ∧ (pc=571 ∨ pc=2250)) ∨
      (w=false ∧ ∃ pc bs, X.get (g,k)=some ⟨pc,.rd a bs⟩ ∧ (pc=2252 ∨ pc=2345 ∨ pc=2423))) :
    X.Access (g,k) a w := by
  rcases h with ⟨rfl,pc,bs,get,_⟩|⟨rfl,pc,bs,get,_⟩
  · exact .inr (.inl ⟨bs,⟨pc,get⟩,rfl⟩)
  · exact .inl ⟨bs,⟨pc,get⟩,rfl⟩

/-- **The conflicting accesses of the count pair and the scratch words are ordered**, but for two
stores of one value. -/
theorem scratch_ordered {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (equal : WarpStoresEqual L X) :
    ByteOrdered L X fun l => Iface.InCount L l ∨ Iface.InScratch L l := by
  have agree := store_agree hp hX hf equal
  rintro e f a b l ⟨hne,we,wf,he,hfe,hw,-⟩ ca cb reg ne
  have ⟨sp,lo,hi⟩ : l.space=.shared ∧ L.sharedBase+212992≤l.addr ∧ l.addr<L.sharedBase+213008 := by
    rcases reg with ⟨sp,lo,hi⟩|⟨sp,lo,hi⟩ <;> exact ⟨sp,by omega,by omega⟩
  obtain ⟨g,k,-,rfl,-,-,ctaA,kindA⟩ := scratch_access hp hX hf he ca sp lo hi
  obtain ⟨g',k',-,rfl,-,-,ctaB,kindB⟩ := scratch_access hp hX hf hfe cb sp lo hi
  have fp := scratch_footprint hp hX hf he hfe ca cb reg
  have cta : g/L.block=g'/L.block := ctaA.symm.trans (ca.2.1.symm.trans (cb.2.1.trans ctaB))
  have accA := thread_access kindA
  have accB := thread_access kindB
  by_cases lane : g=g'
  · subst lane
    have kne : k≠k' := fun h => hne (by subst h; rfl)
    rcases Nat.lt_or_gt_of_ne kne with lt|gt
    · exact .inl (.direct (.inl (.single (.inl (po_of_overlap accA accB rfl lt ⟨l,ca,cb⟩)))))
    · exact .inr (.direct (.inl (.single (.inl (po_of_overlap accB accA rfl gt ⟨l,cb,ca⟩)))))
  rcases kindA with ⟨rfl,pc,bs,gA,pA⟩|⟨rfl,pc,bs,gA,pA⟩ <;>
    rcases kindB with ⟨rfl,pc',bs',gB,pB⟩|⟨rfl,pc',bs',gB,pB⟩
  · rcases write_write_ScratchOrdered hp hX hf agree equal gA pA gB pB fp ca cb cta with h|h|h
    · exact .inl (.direct (.inl h))
    · exact .inr (.direct (.inl h))
    · exact (ne h).elim
  · rcases write_read_ScratchOrdered hp hX hf agree gA pA gB pB cta with h|h
    · exact .inl (.direct (.inl h))
    · exact .inr (.direct (.inl h))
  · rcases write_read_ScratchOrdered hp hX hf agree gB pB gA pA cta.symm with h|h
    · exact .inr (.direct (.inl h))
    · exact .inl (.direct (.inl h))
  · simp at hw

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end
