-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Core.Assembly.SharedLifetime
public import Lemmas.V5.Kernel.Next
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.Tcgen05.TcMmaZeroMask
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.Tmem.AccessCp
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Lemmas.Protocol.CountNth
public import Lemmas.V5.Protocol.SharedLife
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
import Lemmas.Async.AsyncOrigins
import Mathlib.Tactic.SplitIfs
public import Lemmas.V5.Core.Values
public import Lemmas.Tcgen05.TmemRace
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
public import Lemmas.Tcgen05.TcMmaIdealEval
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Protocol.Bar.Groups
public import Lemmas.Protocol.ObservedSync
import Lemmas.Protocol.UnitNotifyWait
import Lemmas.Protocol.ClusterTrace
import Lemmas.Tcgen05.TcProgramOrder
public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.V5.Domain.Trace
import Lemmas.V5.Core.Exec
import Lemmas.Cluster.Unit
import Lemmas.Protocol.ObjectSource
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Lemmas.Protocol.SingleTmaRing.Order
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Lemmas.Protocol.ReachJoint
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Lemmas.Protocol.NamedBarPhaseKeys
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Lemmas.Protocol.UnitNotify
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Mathlib.Tactic.IntervalCases

/-! ## Protocol.Life.Def -/

section

public section

/-! # The asynchronous uses of shared memory whose end is the protocols'

Each statement is about the trace of one execution: an operation issued by a lane of CTA `c`
finishes before an exit of `c` once `c` has exited (`SharedFinished`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX

/-- **A tensor load's arrival finishes before its CTA exits** (observed by a poll of `kv_ready`). -/
@[expose] def LoadNotified (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.notify .load)) (i.1 / L.block)

/-- **A Tensor Core MMA finishes before its CTA exits** (the final commit tracks it and the
epilogue's poll of `o_final` observes it). -/
@[expose] def MmaFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i d s acc mask, X.MmaIssue i d s acc mask → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i .mmaDone) (i.1 / L.block)

/-- **A commit's arrive-on finishes before its CTA exits.** -/
@[expose]
def CommitFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i s rank m, X.Commit i s → TcCommit.target s rank = some m → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.tcNotify rank)) (i.1 / L.block)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Tmem.CellCover -/

section

public section

/-! # A QK issue writes every cell a PV issue reads as A

Pure geometry. The A operand of a PV issue (Layout F, 64 rows of 32 bytes at Tensor Memory address
`a < 256`) reads the cells `(lane (row), a + c)` with `c < 8`; a QK issue with destination `d` and
`d ≤ a`, `a + 8 ≤ d + 128` writes every one of them (the same lane map of Layout F, zero masks). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

theorem qk_writes_a {s s' : OperandSpec} {d a index : Nat} {cell : Cell} {b : Nat}
    (hq : s.descriptor = Lib.qkDesc) (hv : s'.descriptor = Lib.pvDesc)
    (haT : s'.aTmem = some a) (hlo : s.lowCta = s'.lowCta) (hhi : s.highCta = s'.highCta)
    (hd : d + 128 ≤ 512) (hda : d ≤ a) (hae : a + 8 ≤ d + 128) (_ha : a < 2 ^ 16)
    (hc : aCell s' index = some (cell, b)) :
    ∃ row col, writeCell s d [0, 0, 0, 0] row col = some cell := by
  unfold aCell at hc
  simp only [hv, haT, Option.bind_some] at hc
  split at hc
  · rename_i hcond
    obtain ⟨-, hrow, hcol, hfield⟩ := hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    simp only [Lib.pvDesc, TcMma.Operand.rows, TcMma.Operand.extent, CtaGroup.size,
      TcMma.Kind.k, TcMma.Kind.width, halfDatapath] at hrow hcol hfield ⊢
    have hr : index / 32 < 64 := by simpa using hrow
    have ha0 : a / 2 ^ 16 = 0 := by omega
    have ham : a % 2 ^ 16 = a := by omega
    have hdm : d % 2 ^ 16 = d := by omega
    have hd0 : d / 2 ^ 16 = 0 := by omega
    have hsmall : index % 32 / 4 < 8 := by omega
    refine ⟨index / 32, a + index % 32 / 4 - d, ?_⟩
    have hg : s.descriptor.group = .one := by rw [hq]; rfl
    have hm : s.descriptor.m = 64 := by rw [hq]; rfl
    refine writeCell_zeroMask hg hm ?_
    simp only [resultCell, hq, Lib.qkDesc, hd0, hdm, halfDatapath, resultColumns, CtaGroup.size]
    rw [ite_eq_left_of_eq_true _ _
      (eq_true ⟨Lib.qkDesc_valid, .inl rfl, hr, by omega, by simp; omega⟩)]
    simp only [hlo, hhi]
    simp
    omega
  · cases hc
/-- **An issue of the kernel writes every cell of its 128 columns in the lanes of its half
datapath** (the `q`-th group of 16 lanes at lane `32 q`), in its CTA. -/
theorem mma_writes_cell {s : OperandSpec} {d q l col cta : Nat} (hv : Valid s.descriptor)
    (hg : s.descriptor.group = .one) (hm : s.descriptor.m = 64) (hn : s.descriptor.n = 128)
    (hws : s.descriptor.ws = false) (hcta : cta = s.lowCta) (hhi : s.highCta = s.lowCta)
    (hd : d + 128 ≤ 512) (hq4 : q < 4) (hl : l < 16) (hlo : d ≤ col) (hhc : col < d + 128) :
    ∃ row c, writeCell s d [0, 0, 0, 0] row c = some ⟨cta, q * 32 + l, col⟩ := by
  have hd0 : d / 2 ^ 16 = 0 := by omega
  have hdm : d % 2 ^ 16 = d := by omega
  refine ⟨q * 16 + l, col - d, writeCell_zeroMask hg hm ?_⟩
  simp only [resultCell, hd0, hdm, halfDatapath, hg, hm, hn, hws, resultColumns, CtaGroup.size]
  rw [ite_eq_left_of_eq_true _ _
    (eq_true ⟨hv, .inl rfl, by omega, by omega, by simp; omega⟩)]
  simp only [hcta, hhi]
  simp
  omega

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.BarRound -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX

export Softmax.Export (barPos bar_round_facts)

/-- **A rendezvous is not a poll.** -/
public theorem poll_keeps {X : Execution} {g u pc c} {md : BarMode} (key : Nat)
    (get : X.get (g,u) = some ⟨pc,.bar 0 c md⟩) :
    V5.pollRound key ((X.tr g).take (u+1)) = V5.pollRound key ((X.tr g).take u) := by
  have : (X.tr g)[u]? = some ⟨pc,.bar 0 c md⟩ := get
  unfold V5.pollRound
  rw [List.take_add_one, this, List.countP_append]
  simp [V5.okPollAt]

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.AllocBefore -/

section

/-! # Every Tensor Memory access follows lane 0 of warp 0's allocation

An MMA, load or store is past its thread's first `bar.sync 0` (`Export.tc_after_start`), which
lane 0 of warp 0 reached after its allocation (`Export.alloc_before`). The kernel has no copy. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`LifeCp.alloc_before`.** -/
public theorem alloc_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {e : EvId} (hop : Tmem.AccessCp.Op X e) :
    ∃ j pc grp dst n, X.get ((e.1 / L.block) * L.block + 0 * 32, j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr ((e.1 / L.block) * L.block + 0 * 32)).length ∧
      baseCausality L X ((e.1 / L.block) * L.block + 0 * 32, j) e := by
  obtain ⟨h,f⟩ := e
  have get : ∃ pc k, X.get (h,f) = some ⟨pc,.tc k⟩ ∧
      ((∃ d s a mk, k = .mma d s a mk) ∨ (∃ a v s, k = .ld a v s) ∨ ∃ a v s, k = .st a v s) := by
    rcases hop with ⟨d,s,a,mk,pc,he⟩ | ⟨c,hc⟩ | ⟨a,v,s,pc,he⟩ | ⟨a,v,s,pc,he⟩
    · exact ⟨pc,_,he,.inl ⟨d,s,a,mk,rfl⟩⟩
    · exact (Lib.no_cp hX _ c hc).elim
    · exact ⟨pc,_,he,.inr (.inl ⟨a,v,s,rfl⟩)⟩
    · exact ⟨pc,_,he,.inr (.inr ⟨a,v,s,rfl⟩)⟩
  obtain ⟨pc,k,he,hk⟩ := get
  obtain ⟨j,pc,grp,dst,n,get,len,order,-⟩ :=
    Export.alloc_before hp hX hf he (Export.tc_after_start hp hX he hk)
  exact ⟨j,pc,grp,dst,n,get,len,order⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Tmem.LastBar -/

section

public section

/-! # The last mandatory rendezvous before an event

A data lane with a mandatory rendezvous before an event has its last one before it: the rendezvous
whose earlier ones number one fewer. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX

variable {Q L m X} {t : Nat}

private def mandatoryEv (e : Event) : Bool :=
  e.pc == 2241 || e.pc == 2251 || e.pc == 999 || e.pc == 1012

private theorem mandatory_eq (es : List Event) :
    Softmax.Export.mandatory es = es.countP mandatoryEv := by
  induction es with
  | nil => simp [Softmax.Export.mandatory]
  | cons e es ih =>
    unfold Softmax.Export.mandatory at ih ⊢
    simp only [List.countP_cons,mandatoryEv] at ih ⊢
    by_cases h1 : e.pc = 2241 <;> by_cases h2 : e.pc = 2251 <;> by_cases h3 : e.pc = 999 <;>
      by_cases h4 : e.pc = 1012 <;> simp [h1,h2,h3,h4] at ih ⊢ <;> omega

private theorem zero_sites : ∀ pc, (pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012) →
    Lib.zeroSite pc = true := by
  rintro pc (rfl|rfl|rfl|rfl) <;> decide +kernel

/-- **The last mandatory rendezvous before an event.** -/
public theorem last_bar (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256) {sk}
    (nu : ∀ i ev, i < sk → X.get (t,i) = some ev → ∀ f, ev.kind ≠ .ub f)
    (pos : 1 ≤ Softmax.Export.mandatory ((X.tr t).take sk)) :
    ∃ jb pc c, jb < sk ∧ X.get (t,jb) = some ⟨pc,.bar 0 c .sync⟩ ∧
      (pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012) ∧
      Softmax.Export.mandatory ((X.tr t).take jb) + 1 =
        Softmax.Export.mandatory ((X.tr t).take sk) := by
  rw [mandatory_eq] at pos ⊢
  obtain ⟨j,ev,hj,hm,hc⟩ := MbarRing.Slot.exists_nth_countP mandatoryEv
    (xs := (X.tr t).take sk) (show ((X.tr t).take sk).countP mandatoryEv - 1 + 1 ≤ _ by omega)
  have lt : j < sk := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (t,j) = some ev := by
    change (X.tr t)[j]? = some ev
    rw [← List.getElem?_take_of_lt lt]
    exact hj
  rw [List.take_take,Nat.min_eq_left lt.le] at hc
  have pcs : ev.pc = 2241 ∨ ev.pc = 2251 ∨ ev.pc = 999 ∨ ev.pc = 1012 := by
    simp only [mandatoryEv,Bool.or_eq_true,beq_iff_eq] at hm
    omega
  have isb := Lib.zero_event hX hb hget (nu j ev lt hget)
  rw [zero_sites _ pcs] at isb
  obtain ⟨pc,kind⟩ := ev
  cases kind <;> simp [Execution.isBarId] at isb
  rename_i id cnt md
  subst isb
  obtain ⟨rfl,-⟩ := Lib.recorded_bar hX hb hget
  have mj := mandatory_eq ((X.tr t).take j)
  exact ⟨j,pc,cnt,lt,hget,pcs,by rw [mj]; omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Life.Exit -/

section

public section

/-! # What follows an observing poll or the final poll in a lane that exited

A poll of an exited CTA's lane is a canonical spin, so the lane's exit resumes from it
(`Resumes.of_spin`): an update the poll observes is finished (`observed_finished`). A default
lane exits only after its final poll of `o_final` (`exit_poll`): its last rendezvous is at pc 2850
(a data lane never has the worker's final rendezvous), and the epilogue's events after the poll
site follow a successful poll. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.AsyncCopy

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable {K : Kernel} {A : List Assumption}

/-- The exit of one of the CTA's launched threads. -/
@[expose] def OwnerExit (L : Launch) (X : Execution) (c : Nat) (finish : EvId) : Prop :=
  finish.1 < L.threads ∧ finish.1 / L.block = c ∧ ∃ pc, X.get finish = some ⟨pc, .exit⟩

/-- **A present use with an enabling chain to an exit of CTA `c`.** -/
@[expose] def SharedEnabled (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution)
    (c : Nat) (e : Ref) : Prop :=
  X.RefPresent e ∧ ∃ finish, OwnerExit L X c finish ∧
    ((∃ o, o.Enabling ∧
      Relation.TransGen (LifetimeStep L K A X o) (e, true) (.thread finish, false)) ∨
      ∃ i p w o, e = .async i p ∧ Witness L X e w ∧ o.Enabling ∧
        Relation.TransGen (LifetimeStep L K A X o) (.thread w, true) (.thread finish, false))

/-- **An enabled use is finished.** -/
theorem SharedEnabled.finished {c : Nat} {e : Ref} (h : SharedEnabled L K A X c e) :
    SharedFinished L K A X e c := by
  obtain ⟨hp, finish, hExit, hE⟩ := h
  obtain ⟨hthread, hcta, pc, hpc⟩ := hExit
  refine ⟨hp, finish, pc, hthread, hcta, hpc, ?_⟩
  rcases hE with direct | observed
  · exact .inl (.inr direct)
  · exact .inr observed

/-- **An enabled next commit's arrive-on enables the earlier one's**, at a site the assumption
selects. -/
theorem SharedEnabled.of_commit_next {c : Nat} {i j : EvId} {r : Fin 16}
    (hn : CommitNext A X (.async i (.tcNotify r)) (.async j (.tcNotify r)))
    (h : SharedEnabled L K A X c (.async j (.tcNotify r))) :
    SharedEnabled L K A X c (.async i (.tcNotify r)) := by
  have hn' := hn
  simp only [CommitNext] at hn'
  obtain ⟨-, -, -, hpi, hpj, -, -, -⟩ := hn'
  obtain ⟨-, finish, hx, hE⟩ := h
  refine ⟨hpi, finish, hx, ?_⟩
  rcases hE with ⟨o, ho, hch⟩ | ⟨j', p, w, o, he, hobs, ho, hch⟩
  · exact .inl ⟨o, ho, .head (Or.inr (Or.inr ⟨rfl, rfl, .inl hn⟩))
      (.head (Or.inl (DepStep.node hpj)) hch)⟩
  · obtain ⟨rfl, rfl⟩ := Ref.async.inj he
    exact .inl ⟨o, ho, .head (Or.inr (Or.inr ⟨rfl, rfl, .inl hn⟩))
      (.head (Or.inl (DepStep.of_witness L hobs)) hch)⟩


end

/-- **An event that is no exit is followed, in its lane, by the lane's exit** once its CTA
exited. -/
theorem exit_after (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (he : X.get i = some e) (hne : e.kind ≠ .exit) (hx : CtaExited L X (i.1 / L.block)) :
    ∃ finish, OwnerExit L X (i.1 / L.block) finish ∧ TraceBefore X i finish := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨tag, hl⟩ := hx i.1 hg rfl
  rw [List.getLast?_eq_getElem?] at hl
  have hGet : X.get (i.1, (X.tr i.1).length - 1) = some ⟨tag, .exit⟩ := hl
  have hi := PTX.len_of_get he
  have hLast := PTX.len_of_get hGet
  have hlt : i.2 < (X.tr i.1).length - 1 := by
    by_contra hn
    have hIndex : i = (i.1, (X.tr i.1).length - 1) := Prod.ext rfl (by omega)
    have hEq := Option.some.inj ((hIndex ▸ he).symm.trans hGet)
    exact hne (congrArg Event.kind hEq)
  exact ⟨(i.1, (X.tr i.1).length - 1), ⟨hg, rfl, tag, hGet⟩, rfl, hlt, hLast⟩

/-- The later instruction `f` of a thread follows the successful poll `w` of a canonical spin. -/
private theorem resume_of_spin {w f : EvId} {pc ex : Nat} {m : Loc} {q : Nat} {acq : Bool}
    {sc : MbarScope} {K : Kernel} (hw : X.get w = some ⟨pc, .wait m q true acq sc⟩)
    (hs : K.CanonicalSpin pc ex) (hthr : w.1 = f.1) (hlt : w.2 < f.2)
    (hlen : f.2 < (X.tr f.1).length) : Resumes K X w f := by
  refine ⟨⟨hthr, hlt, hlen⟩, ?_⟩
  simp only [hw, Option.map_some, Kind.resume]
  exact ⟨pc, ex, m, q, acq, sc, hw, hs, ⟨hthr, hlt, hlen⟩⟩

/-- **An update a poll observes has an enabling chain to the polling lane's exit**: the poll is a
canonical spin that resumes the lane's exit, after the object's order from the update to the
poll. -/
theorem observed_enabled (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedEnabled L kernel Assumptions.all X (w.1 / L.block) ref := by
  obtain ⟨⟨tag, parity, he⟩, i, j, ri, rj, _, hi, hid, _, hj, hjd, _, _, hij, _, _, _⟩ := hw
  have hp := object_record_present hX.tma (List.mem_of_getElem? hi)
  rw [hid] at hp
  obtain ⟨finish, hExit, htrace⟩ := exit_after hX he (by simp) hx
  obtain ⟨_, hspin⟩ := (Lib.poll_site hX he).2
  exact ⟨hp, finish, hExit, .inl ⟨.mbar mb, trivial,
    .head (.inr (.inl ⟨rfl, rfl, i, j, ri, rj, hi, hid, hj, hjd, hij⟩))
      (Relation.TransGen.mono (fun _ _ => Or.inl) _ _ (.single (DepStep.of_resumes L
        (resume_of_spin he hspin htrace.1 htrace.2.1 htrace.2.2))))⟩⟩

/-- **An update a poll observes finishes before the polling lane's exit.** -/
theorem observed_finished (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X ref (w.1 / L.block) :=
  (observed_enabled hX hw hx).finished

private theorem getD_lt {l : List Nat} (h : ∀ x ∈ l, x < 2853) (k : Nat) : l.getD k 0 < 2853 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hk)

private theorem preloadBar_lt (v : Nat) : Lib.preloadBar v < 2853 := by
  have all : ∀ l ∈ [[192, 201, 212, 222, 227], [236, 243, 254, 264, 269],
      [278, 285, 296, 306, 311]], ∀ x ∈ l, x < 2853 := by decide
  unfold Lib.preloadBar
  cases hk : [[192, 201, 212, 222, 227], [236, 243, 254, 264, 269],
    [278, 285, 296, 306, 311]][v / 5]? with
  | none => simp [List.getD_eq_getElem?_getD, hk]
  | some l =>
    simp only [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    exact getD_lt (all l (List.mem_of_getElem? hk)) _

private theorem dataBar_lt (p lim t : Nat) : Lib.dataBar p lim t < 2853 := by
  have rb (u : Nat) : Lib.roundBar u < 2853 := getD_lt (by decide) _
  unfold Lib.dataBar Lib.dataTail
  split
  · exact getD_lt (by decide) _
  · split
    · exact preloadBar_lt _
    · split_ifs <;> first | omega | exact rb _

/-- **A default lane exits after a successful poll of `o_final`.** -/
theorem exit_poll (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {g kx pc : Nat} (he : X.get (g,kx) = some ⟨pc,.exit⟩)
    (hd : g % L.block < 128) :
    ∃ j < kx, ∃ l q ac sc, X.get (g,j) = some ⟨2565,.wait l q true ac sc⟩ := by
  obtain ⟨u,p,hu,get,ord⟩ := Export.exit_final_bar hp hX he
  have fin := (Export.final_late hp hX get).mpr ord
  simp only [Lib.finalSync, Bool.or_eq_true, beq_iff_eq] at fin
  rcases fin with rfl | rfl
  · obtain ⟨j,l,q,ac,sc,hj,gj⟩ := Export.epilogue_event_poll hp hX hf get (fun f => by simp)
      (by omega) (by omega)
    exact ⟨j, by omega, l, q, ac, sc, gj⟩
  · rcases Export.data_bar_pc hp hX hf get hd with h | ⟨h, -⟩
    · have := dataBar_lt (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block))
        (((X.tr g).take u).countP (Execution.isBarId 0) +
          ((X.tr g).take u).countP (Execution.isBarId 1) -
          ((X.tr g).take u).countP (fun e => e.pc == 2326))
      omega
    · omega

/-- **Lane zero of an exited CTA exits after a successful poll of `o_final`.** -/
theorem final_wait (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {c : Nat} (hc : c < L.grid) (hx : CtaExited L X c) :
    ∃ jw kx l q ac sc, jw < kx ∧ OwnerExit L X c (c * L.block, kx) ∧
      X.get (c * L.block, jw) = some ⟨2565, .wait l q true ac sc⟩ := by
  have hb : L.block = 256 := hp.block
  have hh : c * L.block < L.threads := by
    unfold Launch.threads
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  have hhc : c * L.block / L.block = c := Nat.mul_div_cancel _ (by omega)
  have hhd : c * L.block % L.block < 128 := by rw [Nat.mul_mod_left]; omega
  obtain ⟨pcx, hl⟩ := hx _ hh hhc
  rw [List.getLast?_eq_getElem?] at hl
  obtain ⟨jw, hjk, l, q, ac, sc, hpoll⟩ := exit_poll hp hX hf hl hhd
  exact ⟨jw, _, l, q, ac, sc, hjk, ⟨hh, hhc, pcx, hl⟩, hpoll⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Tmem.DeallocSite -/

section

/-! # Where a deallocation is

The kernel's deallocation event is a data lane's, at pc 2851 after the lane's final
`bar.sync 0`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.Proof PTX.Tmem.Pair

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The deallocation's lane is a data lane, at pc 2851, past a final rendezvous.** -/
public theorem dealloc_site (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) {h kd pc grp dst da n}
    (hd : X.get (h,kd) = some ⟨pc,.tc (.resource grp dst (.dealloc da n))⟩) :
    h % L.block < 128 ∧ pc = 2851 ∧ ∃ u' pch, u' < kd ∧
      X.get (h,u') = some ⟨pch,.bar 0 none .sync⟩ ∧ Lib.finalSync pch = true ∧
      2 ≤ ((X.tr h).take u').countP (Execution.isBarId 0) := by
  have tc : isTcColl ⟨pc,.tc (.resource grp dst (.dealloc da n))⟩ = true := rfl
  have pcs := Export.tmem_event_pc hX hd (by simp [isTmemOp])
  obtain ⟨i,w,-,-,eq⟩ := Export.tc_operand hp hX hf base hd tc
  have wh := Export.tc_pc_where hp hX hf hd tc
  have is2851 : pc = 2851 := by
    simp only [Lib.resPcs, List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with rfl|rfl|rfl|rfl
    · simp [tcStatic, Lib.opStatic] at eq
    · simp [tcStatic, Lib.opStatic] at eq
    · rfl
    · simp [Lib.loopTcPcs] at wh
  subst is2851
  refine ⟨Export.tc_data_lane hp hX hf hd tc,rfl,?_⟩
  exact Export.final_bar_before hp hX hd (fun f h => nomatch h) (by simp [Lib.afterFinal])

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Tmem.WriteOrder -/

section

public section

/-! # Tensor Memory writes are ordered, given the two cross-role orders

By column class, two writes of one cell are, in one CTA:

* two QK MMAs, or two PV MMAs: one MMA lane (the elected lane of warp 7), one accumulator,
  pipelined in program order (`Before.of_mma_po`);
* two probability stores, or two rescale stores: one data thread (`split_thread`), pipelined in
  program order (`StoreDoneBefore.of_po`);
* a QK MMA and a probability store of one score buffer (`QkStoreOrder`), and a PV MMA and a
  rescale store (`PvStoreOrder`): the cross-role orders;
* the other pairs share no cell: the score buffers (columns `[0, 256)`, the probabilities in the
  first 64 of each) and the accumulator (`[256, 384)`) are disjoint. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The QK/probability-store order**: a QK MMA and a probability store (pc 1009) of one CTA with
the MMA's destination buffer are ordered, the MMA done before the store or the store done before
the MMA. -/
@[expose] def QkStoreOrder (L : Launch) (X : Execution) : Prop :=
  ∀ (x y : EvId) (pc d a : Nat) (s : OperandSpec) (acc : Bool) (mask : List Nat)
    (vals : List Value) (sh : TcShape),
    X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩ → (∃ j : Fin 8, pc = Lib.qkIssue j) →
    X.get y = some ⟨1009, .tc (.st a vals sh)⟩ → x.1 / L.block = y.1 / L.block →
    d = a % 2 ^ 21 → DoneBefore L X x y ∨ StoreDoneBefore L X y x

/-- **The PV/rescale order**: a PV MMA and a rescale store (pc 2328) of one CTA are ordered. -/
@[expose] def PvStoreOrder (L : Launch) (X : Execution) : Prop :=
  ∀ (x y : EvId) (pc d a : Nat) (s : OperandSpec) (acc : Bool) (mask : List Nat)
    (vals : List Value) (sh : TcShape),
    X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩ → (∃ j : Fin 8, pc = Lib.pvIssue j) →
    X.get y = some ⟨2328, .tc (.st a vals sh)⟩ → x.1 / L.block = y.1 / L.block →
    DoneBefore L X x y ∨ StoreDoneBefore L X y x

/-- **An MMA event of the kernel is its CTA's elected lane of warp 7.** -/
public theorem mma_leader (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {x : EvId} {pc d s acc mask}
    (hx : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) :
    Protocol.KV.leader L X (x.1 / L.block) 7 = x.1 ∧ x.1 % L.block / 32 = 7 := by
  obtain ⟨g,k⟩ := x
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨wx,⟨ex,mx,wnx⟩,-⟩ := Mma.Export.read_slot hp hX hf words hx
  have lx := Protocol.KV.leader_eq hX (V5.Frame.lt_of_get hX hx)
    ⟨ex,(List.take_sublist k _).subset mx,wnx⟩
  rw [wx] at lx
  exact ⟨lx,wx⟩

/-- Two MMA events of the kernel in one CTA are of one thread: the CTA's elected lane. -/
public theorem mma_thread (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {x y : EvId} {pc pc' d d' s s' acc acc' mask mask'}
    (hx : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩)
    (hy : X.get y = some ⟨pc', .tc (.mma d' s' acc' mask')⟩)
    (cta : x.1 / L.block = y.1 / L.block) : x.1 = y.1 := by
  obtain ⟨lx,-⟩ := mma_leader hp hX hf hx
  obtain ⟨ly,-⟩ := mma_leader hp hX hf hy
  rw [cta] at lx
  exact lx.symm.trans ly

variable (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
  (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
    a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
    bs = (V5.Core.b32 0).toBytes.map some)
include hp hX hf base

/-- **Two MMAs writing one cell are of one thread and one accumulator.** -/
theorem mm_one {x y : EvId} {cell : Cell} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} (hx : X.MmaCell x cell) (hy : X.MmaCell y cell)
    (ix : X.MmaIssue x d s acc mask) (iy : X.MmaIssue y d' s' acc' mask') :
    x.1 < L.threads ∧ x.1 = y.1 ∧ SameAccumulator d s d' s' := by
  obtain ⟨pc,dx,sx,ax,mx,gx,cx,l1,h1,lx,hx',kx⟩ := mma_write_cell hp hX hf base hx
  obtain ⟨pc',dy,sy,ay,my,gy,cy,l2,h2,ly,hy',ky⟩ := mma_write_cell hp hX hf base hy
  obtain ⟨q,ix⟩ := ix
  obtain ⟨q',iy⟩ := iy
  rw [gx] at ix
  rw [gy] at iy
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at ix iy
  obtain ⟨-,rfl,rfl,-,-⟩ := ix
  obtain ⟨-,rfl,rfl,-,-⟩ := iy
  have cta : x.1 / L.block = y.1 / L.block := cx.symm.trans cy
  refine ⟨V5.Frame.lt_of_get hX gx,mma_thread hp hX hf gx gy cta,?_⟩
  have dd : dx = dy := by
    rcases kx with ⟨-,-,k1,-⟩ | ⟨-,-,k1,-⟩ <;> rcases ky with ⟨-,-,k2,-⟩ | ⟨-,-,k2,-⟩ <;> omega
  subst dd
  have desc : sx.descriptor = sy.descriptor := by
    rcases kx with ⟨-,-,k1,e1⟩ | ⟨-,-,k1,e1⟩ <;> rcases ky with ⟨-,-,k2,e2⟩ | ⟨-,-,k2,e2⟩
    · exact e1.trans e2.symm
    · omega
    · omega
    · exact e1.trans e2.symm
  exact ⟨rfl,by rw [desc],by rw [desc],by rw [lx,ly,cta],by rw [hx',hy',cta]⟩

omit hp hX hf base in
/-- The columns of a probability store cell: the first 64 columns of its buffer. -/
theorem p_cols {g ba w j : Nat} (hba : ba = 0 ∨ ba = 128) (hj : j < 32) :
    ba ≤ (tcDataCell L g (.s16x32bx2 32) (ba + w * 2 ^ 21) j).column ∧
      (tcDataCell L g (.s16x32bx2 32) (ba + w * 2 ^ 21) j).column < ba + 64 ∧
      (tcDataCell L g (.s16x32bx2 32) (ba + w * 2 ^ 21) j).cta = g / L.block := by
  rw [cell_split L g ba 32 w j (by omega)]
  refine ⟨?_,?_,rfl⟩ <;> dsimp only <;> split_ifs <;> omega

omit hp hX hf base in
/-- The columns of a rescale store cell: the first 128 columns of the accumulator. -/
theorem o_cols {g w j : Nat} (hj : j < 64) :
    256 ≤ (tcDataCell L g (.s16x32bx2 64) (256 + w * 2 ^ 21) j).column ∧
      (tcDataCell L g (.s16x32bx2 64) (256 + w * 2 ^ 21) j).column < 384 ∧
      (tcDataCell L g (.s16x32bx2 64) (256 + w * 2 ^ 21) j).cta = g / L.block := by
  rw [cell_split L g 256 64 w j (by omega)]
  refine ⟨?_,?_,rfl⟩ <;> dsimp only <;> split_ifs <;> omega

/-- **Two stores writing one cell are of one thread.** -/
theorem ss_one {x y : EvId} {cell : Cell} (hx : StoreCell L X x cell) (hy : StoreCell L X y cell) :
    x.1 < L.threads ∧ x.1 = y.1 := by
  obtain ⟨lx,tx,kx⟩ := st_write_cell hp hX hf base hx
  obtain ⟨ly,ty,ky⟩ := st_write_cell hp hX hf base hy
  refine ⟨tx,?_⟩
  rcases kx with ⟨a,v,ba,w,j,-,rfl,hb,hj,hc⟩ | ⟨a,v,w,j,-,rfl,hj,hc⟩ <;>
    rcases ky with ⟨a',v',ba',w',j',-,rfl,hb',hj',hc'⟩ | ⟨a',v',w',j',-,rfl,hj',hc'⟩
  · obtain ⟨c1,c2,c3⟩ := p_cols (L := L) (g := x.1) (w := w) hb hj
    obtain ⟨d1,d2,d3⟩ := p_cols (L := L) (g := y.1) (w := w') hb' hj'
    rw [← hc] at c1 c2 c3
    rw [← hc'] at d1 d2 d3
    have : ba = ba' := by omega
    subst this
    exact split_thread (by omega) hj hj' lx ly (c3.symm.trans d3) (hc.symm.trans hc')
  · obtain ⟨c1,c2,c3⟩ := p_cols (L := L) (g := x.1) (w := w) hb hj
    obtain ⟨d1,d2,d3⟩ := o_cols (L := L) (g := y.1) (w := w') hj'
    rw [← hc] at c1 c2 c3
    rw [← hc'] at d1 d2 d3
    omega
  · obtain ⟨c1,c2,c3⟩ := o_cols (L := L) (g := x.1) (w := w) hj
    obtain ⟨d1,d2,d3⟩ := p_cols (L := L) (g := y.1) (w := w') hb' hj'
    rw [← hc] at c1 c2 c3
    rw [← hc'] at d1 d2 d3
    omega
  · exact split_thread (by omega) hj hj' lx ly
      ((o_cols (L := L) (g := x.1) (w := w) hj).2.2.symm.trans
        (hc ▸ hc' ▸ (o_cols (L := L) (g := y.1) (w := w') hj').2.2 ▸ rfl)) (hc.symm.trans hc')

/-- **An MMA and a store writing one cell are ordered**, given the two cross-role orders. -/
theorem ms_order (qk : QkStoreOrder L X) (pv : PvStoreOrder L X) {x y : EvId} {cell : Cell}
    (hx : X.MmaCell x cell) (hy : StoreCell L X y cell) :
    Before L X x y ∨ StoreDoneBefore L X y x := by
  obtain ⟨pc,d,s,acc,mask,gx,cx,l1,h1,-,-,kx⟩ := mma_write_cell hp hX hf base hx
  obtain ⟨-,-,ky⟩ := st_write_cell hp hX hf base hy
  rcases ky with ⟨a,v,ba,w,j,gy,rfl,hb,hj,hc⟩ | ⟨a,v,w,j,gy,rfl,hj,hc⟩
  · obtain ⟨c1,c2,c3⟩ := p_cols (L := L) (g := y.1) (w := w) hb hj
    rw [← hc] at c1 c2 c3
    rcases kx with ⟨j',hpc,hd,-⟩ | ⟨-,-,hd,-⟩
    · have hmod : (ba + w * 2 ^ 21) % 2 ^ 21 = ba := by omega
      rcases qk x y pc d _ s acc mask v _ gx ⟨j',hpc⟩ gy (cx.symm.trans c3)
        (by omega) with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · omega
  · obtain ⟨c1,c2,c3⟩ := o_cols (L := L) (g := y.1) (w := w) hj
    rw [← hc] at c1 c2 c3
    rcases kx with ⟨-,-,hd,-⟩ | ⟨j',hpc,hd,-⟩
    · omega
    · rcases pv x y pc d _ s acc mask v _ gx ⟨j',hpc⟩ gy (cx.symm.trans c3) with h | h
      · exact .inl (.inl h)
      · exact .inr h

/-- **No two Tensor Memory writes are unordered**, given the two cross-role orders. -/
theorem writes_safe (qk : QkStoreOrder L X) (pv : PvStoreOrder L X) :
    ¬ WritesUnsafe L X :=
  writesSafe_of (Lib.no_cp hX) (no_shift hX)
    (fun hx hy => mm_of_po (fun {_ _ _ _ _ _ _ _ _ _ _} hx' hy' ix iy =>
      mm_one hp hX hf base hx' hy' ix iy) hx hy)
    (fun hx hy => ms_order hp hX hf base qk pv hx hy)
    (fun hx hy => ss_of_po (fun hx' hy' => ss_one hp hX hf base hx' hy') hx hy)

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.AccDone -/

section

public section

/-! # The source of an accumulator read is done

An accumulator read's source MMA is done: by the observed commit, or by the D to D pipeline with the
reader (an earlier MMA of the lane with the same accumulator), whose completion the done reader
forces (`CompletionClosed`). The two MMAs have the same footprint: their descriptors are those of
their D column class (QK below 256, PV at 256), and their masks are zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The descriptor, masks and CTAs of an MMA writing a cell are determined by its D column. -/
theorem mma_class (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {x : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {pc : Nat}
    (he : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) :
    mask = [0, 0, 0, 0] ∧ s.lowCta = x.1 / L.block ∧ s.highCta = x.1 / L.block ∧
      ((d < 256 ∧ s.descriptor = Lib.qkDesc) ∨ (d = 256 ∧ s.descriptor = Lib.pvDesc)) := by
  obtain ⟨g, k⟩ := x
  obtain ⟨hmask, lo, hi, b, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, -, hd, -, desc⟩ := qk
    exact ⟨hmask, lo, hi, .inl ⟨by omega, desc⟩⟩
  · obtain ⟨j, -, hd, -, desc⟩ := pv
    exact ⟨hmask, lo, hi, .inr ⟨hd, desc⟩⟩

/-- **An accumulator read's source MMA is done**, given the reader is. -/
theorem acc_mma_done (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) (hG : SyncGuarded L kernel X)
    {r : EvId} {cell : Cell} (hdr : X.async.mmaDone r = true) (hr : X.MmaReadCell r cell)
    {src : EvId} (hs : ReadSource L X .acc src r cell) (hm : X.MmaCell src cell) :
    X.async.mmaDone src = true := by
  have hrw := mma_read_write hp hX hf base hr
  rcases hs.2.2.1 with (hdn | hpl) | ⟨⟨a', vals', sh', hst⟩, -⟩ | ⟨-, -, c, d, s, acc, mask, hcc, -⟩
  · exact hdn.done hX.tcCommit
  · obtain ⟨hw, hbc, d1, s1, a1, m1, d2, s2, a2, m2, ⟨p1, h1⟩, ⟨p2, h2⟩, same⟩ := id hpl
    obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, hc0⟩ := hm
    obtain ⟨dr, sr, ar, mr, rowr, colr, ⟨pcr, hr0⟩, hcr⟩ := hrw
    have e1 := get_tc_inj h0 h1
    have e2 := get_tc_inj hr0 h2
    simp only [TcKind.mma.injEq] at e1 e2
    obtain ⟨hd1, hs1, -, hm1⟩ := e1
    obtain ⟨hd2, hs2, -, hm2⟩ := e2
    subst hd1 hs1 hm1 hd2 hs2 hm2
    obtain ⟨hmk1, lo1, hi1, c1⟩ := mma_class hp hX hf base h0
    obtain ⟨hmk2, lo2, hi2, c2⟩ := mma_class hp hX hf base hr0
    have cta : src.1 / L.block = r.1 / L.block :=
      ((mma_cells hp hX hf base (.inl ⟨_, _, _, _, row, col, ⟨_, h0⟩, hc0⟩)).1.symm).trans
        (mma_cells hp hX hf base (.inl ⟨_, _, _, _, rowr, colr, ⟨_, hr0⟩, hcr⟩)).1
    have hthr : src.1 = r.1 := mma_thread hp hX hf h0 hr0 cta
    have hg : src.1 < L.threads := V5.Frame.lt_of_get hX h0
    obtain ⟨hsd, hsm, hsn, hslo, hshi⟩ : SameAccumulator d0 s0 dr sr := same
    have hdd : s0.descriptor = sr.descriptor := by
      rcases c1 with ⟨h1', e1'⟩ | ⟨h1', e1'⟩ <;> rcases c2 with ⟨h2', e2'⟩ | ⟨h2', e2'⟩
      · rw [e1', e2']
      · omega
      · omega
      · rw [e1', e2']
    have hlo : s0.lowCta = sr.lowCta := by rw [lo1, lo2, hthr]
    have hhi : s0.highCta = sr.highCta := by rw [hi1, hi2, hthr]
    have hlt : src.2 < r.2 := by
      rcases Nat.lt_trichotomy src.2 r.2 with h | h | h
      · exact h
      · exact absurd (Prod.ext hthr h) hs.1
      · exact (writeBefore_asymm hX hG hs.2.2.1 (.inl (Before.of_mma_po ⟨_, hr0⟩ ⟨_, h0⟩
          (hthr ▸ hg) hthr.symm h ⟨hsd.symm, hsm.symm, hsn.symm, hslo.symm,
            hshi.symm⟩))).elim
    exact hX.mmaCompletion src r ⟨hthr, hlt, hpl, d0, s0, a0, m0, dr, sr, ar, mr, ⟨_, h0⟩,
      ⟨_, hr0⟩, fun row' col' => by
        rw [hmk1, hmk2, ← hsd]
        exact writeCell_congr hdd hlo hhi _ _ _ _,
      row, col, cell, hc0⟩ hdr
  · obtain ⟨pc, hst⟩ := hst
    obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩ := hm
    cases get_tc_inj h0 hst
  · obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩ := hm
    obtain ⟨pcc, hcc'⟩ := hcc
    cases get_tc_inj h0 hcc'

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.AsyncDone -/

section

/-! # Every MMA is done before every deallocation of its CTA

The deallocation's lane polled `o_final` successfully (pc 2565) before it. The poll observes the
CTA's one final commit (pc 2553, by the MMA warp's leader), which tracks every MMA of the lane
before it; the lane's MMAs are before the commit since the lane, which reached its final
rendezvous after the MMA, issued the commit after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress
    PTX.MbarRing PTX.AsyncCopy PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}


/-- **A successful poll of `o_final` observes the final commit of the CTA's MMA leader.** -/
public theorem poll_observes (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {h jw l q ac sc}
    (hpoll : X.get (h,jw) = some ⟨2565,.wait l q true ac sc⟩) :
    ∃ ic spi rank, X.get (Protocol.KV.leader L X (h / L.block) 7, ic) =
        some ⟨2553,.tc (.commit spi)⟩ ∧
      TcCommit.target spi rank = some (Protocol.OFinal.obj L (h / L.block)) ∧
      rank ∈ X.tcNotified (Protocol.KV.leader L X (h / L.block) 7, ic) ∧
      AsyncCopy.WaitObserves X (.async (Protocol.KV.leader L X (h / L.block) 7, ic)
        (.tcNotify rank)) (h,jw) (Protocol.OFinal.obj L (h / L.block)) true .cta := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Protocol.OFinal.final_wait rows (lt_of_get hX hpoll) hpoll
  have hq := Protocol.OFinal.wait_first hp hX hf rows hpoll
  have o := Protocol.OFinal.history (c := h / L.block) hp hX hf rows init
  obtain ⟨ic,pc',sp,rank,hget,hm,ht,-,wit⟩ := o.observes_witness hX
    (Protocol.OFinal.final_reach (h := h) hp hX hf rows init) hpoll (u := 0) hq
  obtain ⟨hrank,hwo⟩ := Witness.waitObserves_tcNotify wit hpoll
  obtain ⟨rfl,-,-,-⟩ := Protocol.OFinal.commit_info rows (lt_of_get hX hget) hget ht
  exact ⟨ic,sp,rank,hget,ht,hrank,hwo⟩


/-- **The MMA's issue pc is one of the sixteen.** -/
private theorem issue_pc {pc : Nat}
    (h : (∃ j : Fin 8, pc = Lib.qkIssue j) ∨ ∃ j : Fin 8, pc = Lib.pvIssue j) :
    pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,2530,2533,2535,2537,2539,2541,2543,2545] := by
  rcases h with ⟨j,h⟩ | ⟨j,h⟩ <;> subst h <;> fin_cases j <;> decide

/-- **An MMA is done before every event that follows a successful poll of `o_final` of its CTA.**
The poll observes the CTA's final commit, which follows every MMA of the lane. -/
public theorem mma_done_final (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    {y0 i0 pc0 dd sp acc mask} (he : X.get (y0,i0) = some ⟨pc0,.tc (.mma dd sp acc mask)⟩)
    (shape : (∃ j : Fin 8, pc0 = Lib.qkIssue j) ∨ ∃ j : Fin 8, pc0 = Lib.pvIssue j)
    {h jw l q ac sc} (hpoll : X.get (h,jw) = some ⟨2565,.wait l q true ac sc⟩)
    (hc : h / L.block = y0 / L.block) {e : EvId} (po : baseCausality L X (h,jw) e) :
    DoneBefore L X (y0,i0) e := by
  have issue := issue_pc shape
  obtain ⟨lead,-⟩ := mma_leader hp hX hf he
  have hg : y0 < L.threads := lt_of_get hX he
  obtain ⟨ic,spi,rank,hgc,hti,hrk,hobs⟩ := poll_observes hp hX hf rows init hpoll
  rw [hc, lead] at hgc hrk hobs
  rw [hc] at hti
  have hj := Mma.Export.mma_before_final hp hX hf (fun h => Protocol.Shared.role_bytes hp hX h)
    hgc he issue
  have htr : TracksMma X (y0,i0) (y0,ic) := ⟨rfl,hj,.inl ⟨dd,sp,acc,mask,pc0,he⟩,spi,2553,hgc⟩
  refine .inl ⟨(h,jw),.cta,⟨_,_,⟨(y0,ic),spi,rank,rfl,htr,⟨2553,hgc⟩,hti,hrk⟩,hobs⟩,?_,po⟩
  have hh' : h < L.threads := lt_of_get hX hpoll
  refine ⟨⟨hg,hh',?_⟩,hh',hg,hc⟩
  show L.clusterOfCta (y0 / L.block) = L.clusterOfCta (h / L.block)
  rw [hc]

/-- **`AsyncDoneDealloc`**: every MMA is done before every deallocation of its CTA. -/
public theorem async_done (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (PTX.V5.Core.b32 0).toBytes.map some) :
    Tmem.AccessCp.AsyncDoneDealloc L X := by
  intro i d pc a n grp dst hi hd hc
  obtain ⟨y0,i0⟩ := i
  obtain ⟨h,kd⟩ := d
  obtain ⟨dd,sp,acc,mask,pc0,he⟩ : ∃ dd sp acc mask pc0,
      X.get (y0,i0) = some ⟨pc0,.tc (.mma dd sp acc mask)⟩ := by
    rcases hi with ⟨dd,sp,acc,mask,pc0,he⟩ | ⟨c,hc'⟩
    · exact ⟨dd,sp,acc,mask,pc0,he⟩
    · exact (Lib.no_cp hX _ c hc').elim
  obtain ⟨lh,pc2851,u',pch,hu',hh,fh,ord⟩ := dealloc_site hp hX hf base hd
  have len : kd < (X.tr h).length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨-,-,-,b,hcol⟩ := Mma.Export.columns hp hX hf base he
  subst pc2851
  obtain ⟨jw,l,q,ac,sc,hjw,hpoll⟩ := Export.epilogue_event_poll hp hX hf hd (fun _ => nofun)
    (by omega) (by omega)
  exact mma_done_final hp hX hf rows init he (by
      rcases hcol with ⟨j,h,-⟩ | ⟨j,h,-⟩
      · exact .inl ⟨j,h⟩
      · exact .inr ⟨j,h⟩) hpoll hc
    (.single (.inl (po_of_source_not_access rfl hjw len (by rw [hpoll]; rfl))))

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.Tmem.BlockCounts -/

section

public section

/-! # The commits before an MMA issue

A QK issue of block `b` is preceded by at most `b / 2` commits to the score slot of its parity, a PV
issue of block `b - 1` by at most `b - 1` done commits. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing
open PTX.V5.Core (countP_take_mono)
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **At most `b / 2` score commits of the slot precede the QK issue of block `b`.** -/
public theorem qk_commits_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (words : RoleBytes L X)
    {c s y k pc dst sp' acc mask b}
    (hy : y < L.threads)
    (he : X.get (y,k) = some ⟨pc,.tc (.mma dst sp' acc mask)⟩)
    (qk : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498]) (warp : y%L.block/32 = 7)
    (hb : V5.pollRound 2462 ((X.tr y).take k) = b+1) (slot : s.val = b%2) :
    ((X.tr y).take k).countP (commitsTo ((Object.score s).loc L c)) ≤ b/2 := by
  apply Lib.count_le_tags (fun j => (V5.pollRound 2462 (((X.tr y).take k).take j) - 1)/2)
  · intro j e atJ kind
    obtain ⟨ji,atJ'⟩ := take_event atJ
    obtain ⟨sp,get,sl⟩ := score_receipt hp hX hf rows hy atJ' kind
    obtain ⟨pos,-,-⟩ := Mma.Export.score_polls hp hX hf warp get
    have lt := Mma.Export.score_commit_lt hp hX hf words warp get ji he qk
    rw [List.take_take,Nat.min_eq_left ji.le]
    omega
  · intro j j' e f ekh ek ejh ej eq
    obtain ⟨ji,ek'⟩ := take_event ekh
    obtain ⟨ji',ej'⟩ := take_event ejh
    obtain ⟨sp1,get1,s1⟩ := score_receipt hp hX hf rows hy ek' ek
    obtain ⟨sp2,get2,s2⟩ := score_receipt hp hX hf rows hy ej' ej
    obtain ⟨p1,-,-⟩ := Mma.Export.score_polls hp hX hf warp get1
    obtain ⟨p2,-,-⟩ := Mma.Export.score_polls hp hX hf warp get2
    rw [List.take_take,List.take_take,Nat.min_eq_left ji.le,Nat.min_eq_left ji'.le] at eq
    exact Mma.Export.score_unique hp hX hf words warp get1 get2 (by omega)

/-- **At most `b - 1` done commits precede the PV issue that follows `b` PV polls.** -/
public theorem pv_commits_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (words : RoleBytes L X)
    {c y k pc dst sp' acc mask b}
    (hy : y < L.threads) (he : X.get (y,k) = some ⟨pc,.tc (.mma dst sp' acc mask)⟩)
    (pv : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545]) (warp : y%L.block/32 = 7)
    (hb : V5.pollRound 2510 ((X.tr y).take k) = b) :
    ((X.tr y).take k).countP (commitsTo (Object.done.loc L c)) ≤ b-1 := by
  apply Lib.count_le_tags (fun j => V5.pollRound 2510 (((X.tr y).take k).take j) - 1)
  · intro j e atJ kind
    obtain ⟨ji,atJ'⟩ := take_event atJ
    obtain ⟨sp,get⟩ := P.done_receipt hp hX hf rows hy atJ' kind
    obtain ⟨pos,-⟩ := Mma.Export.done_shuffles hp hX hf warp get
    have lt := Mma.Export.done_commit_lt hp hX hf words warp get ji he pv
    rw [List.take_take,Nat.min_eq_left ji.le]
    omega
  · intro j j' e f ekh ek ejh ej eq
    obtain ⟨ji,ek'⟩ := take_event ekh
    obtain ⟨ji',ej'⟩ := take_event ejh
    obtain ⟨sp1,get1⟩ := P.done_receipt hp hX hf rows hy ek' ek
    obtain ⟨sp2,get2⟩ := P.done_receipt hp hX hf rows hy ej' ej
    obtain ⟨p1,-⟩ := Mma.Export.done_shuffles hp hX hf warp get1
    obtain ⟨p2,-⟩ := Mma.Export.done_shuffles hp hX hf warp get2
    rw [List.take_take,List.take_take,Nat.min_eq_left ji.le,Nat.min_eq_left ji'.le] at eq
    exact Mma.Export.done_unique hp hX hf words warp get1 get2 (by omega)

/-- **At most `(b - 1) / 2 + 1` score commits of the slot of parity `(b - 1) % 2` precede the PV
issue that follows at most `b + 1` ready polls.** -/
public theorem pv_scores_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (words : RoleBytes L X)
    {c s y k b} (hy : y < L.threads) (warp : y%L.block/32 = 7)
    (hb : V5.pollRound 2462 ((X.tr y).take k) ≤ b+1) (slot : s.val = (b-1)%2) :
    ((X.tr y).take k).countP (commitsTo ((Object.score s).loc L c)) ≤ (b-1)/2+1 := by
  apply Lib.count_le_tags (fun j => (V5.pollRound 2462 (((X.tr y).take k).take j) - 1)/2)
  · intro j e atJ kind
    obtain ⟨ji,atJ'⟩ := take_event atJ
    obtain ⟨sp,get,sl⟩ := score_receipt hp hX hf rows hy atJ' kind
    obtain ⟨pos,-,-⟩ := Mma.Export.score_polls hp hX hf warp get
    have mono := countP_take_mono (V5.okPollAt 2462) (X.tr y) ji.le
    rw [List.take_take,Nat.min_eq_left ji.le]
    change V5.pollRound 2462 _ ≤ V5.pollRound 2462 _ at mono
    omega
  · intro j j' e f ekh ek ejh ej eq
    obtain ⟨ji,ek'⟩ := take_event ekh
    obtain ⟨ji',ej'⟩ := take_event ejh
    obtain ⟨sp1,get1,s1⟩ := score_receipt hp hX hf rows hy ek' ek
    obtain ⟨sp2,get2,s2⟩ := score_receipt hp hX hf rows hy ej' ej
    obtain ⟨p1,-,-⟩ := Mma.Export.score_polls hp hX hf warp get1
    obtain ⟨p2,-,-⟩ := Mma.Export.score_polls hp hX hf warp get2
    rw [List.take_take,List.take_take,Nat.min_eq_left ji.le,Nat.min_eq_left ji'.le] at eq
    have par : (V5.pollRound 2462 ((X.tr y).take j) - 1)%2 =
        (V5.pollRound 2462 ((X.tr y).take j') - 1)%2 := by omega
    exact Mma.Export.score_unique hp hX hf words warp get1 get2 (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Life.Own -/

section

public section

/-! # Every use of a CTA's shared memory is of the issuer's CTA

The uses of shared memory are the mbarrier events of a lane (`mbar_use`), its shared accesses
(`Lib.read_intents`, `Lib.write_intents`), the copies of a tensor load, and the operand reads of an
MMA, each in the CTA of the issuing lane. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX MbarRow

private theorem copy_local : V5.Domain.OpPcsFast kernel.code
    (fun op => V5.Cert.Scan.tensorOp op && !Lib.localCopyOp op) [] = true := by
  decide +kernel

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A named mbarrier is of the naming lane's CTA.** -/
theorem mbar_own {g k e l} (rows : MbarRows Q L X) (hg : g < L.threads)
    (he : X.get (g,k) = some e) (hm : RowCert.MbarOf e l) : l.cta = g / L.block := by
  have key : ∀ {n}, l = loc L g n → l.cta = g / L.block := fun h => by rw [h]; rfl
  cases mbar_use rows hg he hm with
  | startup _ h | dispatch _ h => cases h
  | prologue _ h =>
    cases h with
    | init _ _ addr => exact key addr
    | preloadArrive _ _ addr _ | preloadCopy _ _ addr _ => exact key addr
  | softmax _ h => cases h <;> exact key ‹_›
  | epilogue _ h => cases h; exact key ‹_›
  | loader _ h => cases h <;> exact key ‹_›
  | mma _ h => cases h <;> exact key ‹_›

/-- **A tensor load's destination is in its issuer's CTA.** -/
theorem tensor_base (hX : Consistent L kernel Assumptions.all m X) {g k pc a s}
    (he : X.get (g,k) = some ⟨pc,.tensorIssue a s⟩) : s.sharedBase.cta = g / L.block := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hop := Lib.fires_tensor_op fire rfl
  have hl : Lib.localCopyOp ins.op = true := by
    by_contra hn
    have : (V5.Cert.Scan.tensorOp ins.op && !Lib.localCopyOp ins.op) = true := by
      simp [hop, Bool.eq_false_iff.mpr hn]
    exact absurd (V5.Domain.OpPcsFast.mem copy_local code this) (by simp)
  exact Lib.fires_copy_base hl fire rfl

/-- **A shared access of a lane or of one of its asynchronous stages is of the lane's CTA.** -/
theorem intent_own (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {ref} {a w} (hint : X.Intent ref a w)
    (hsp : a.loc.space = .shared) : a.loc.cta = ref.issuer.1 / L.block := by
  cases w
  · rcases Lib.read_intents hX hint with ⟨⟨g,k⟩,pc,bs,rfl,get⟩ | ⟨⟨g,k⟩,isB,j,rfl,foot⟩ |
      ⟨i,x,y,z,addr,sp,rfl,-,loc,-⟩
    · exact (Protocol.Alloc.read_box hp hX get (Shared.shared_read_site hX get hsp)).2.1
    · rcases foot with ⟨dst,s,acc,mask,⟨pc,get⟩,byte⟩ | ⟨c,_,_,cp,_⟩
      · obtain ⟨-,-,tile⟩ := Mma.Export.operands_all hp hX hf get
        cases isB
        · exact (tile .a j _ byte).2.1
        · exact (tile .b j _ byte).2.1
      · exact (Lib.no_cp hX (g,k) c cp).elim
    · exact absurd hsp (by rw [Protocol.Alloc.tensor_read_space loc]; nofun)
  · rcases Lib.write_intents hX hint with ⟨⟨g,k⟩,pc,bs,rfl,get⟩ |
      ⟨⟨g,k⟩,x,y,z,addr,sp,rfl,⟨pc,issue⟩,byte,-⟩
    · obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX get
      · cases bad
      exact Lib.code_write_cta code fire hsp
    · simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at byte
      obtain ⟨slot,-,hl⟩ := byte
      rw [← hl]
      exact tensor_base hX issue

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Life.Commit -/

section

public section

/-! # A commit's arrival finishes before its CTA exits

The kernel's four commits are the MMA warp's elected lane's, each with the one-CTA group and the
rank-zero target of its own CTA: to a score slot (pc 2499), to a slot's empty barrier (pc 2546), to
`o_done` (pc 2548), and to `o_final` (pc 2553). The final one is observed by the poll of `o_final`
that every default lane makes before its exit. The empty and done commits of an exited CTA are
followed by the lane's next commit, and the assumption `commitOrder` orders their arrivals before
that commit's (`CommitNext`). A score commit is observed by a poll of the softmax lanes (the open
`ScoreObserved`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.AsyncCopy
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every score commit of an exited CTA is observed** by a successful poll of a lane of its
CTA. -/
@[expose] def ScoreObserved (L : Launch) (X : Execution) : Prop :=
  ∀ g k sp rank m, X.get (g, k) = some ⟨2499, .tc (.commit sp)⟩ →
    TcCommit.target sp rank = some m → CtaExited L X (g / L.block) →
    ∃ h j acq ws, h / L.block = g / L.block ∧
      WaitObserves X (.async (g, k) (.tcNotify rank)) (h, j) m acq ws

private theorem target_zero {c a : Nat} {r : Fin 16} {l : Loc}
    (h : TcCommit.target ⟨.one, ⟨.shared, c, a⟩, 1, c, 1⟩ r = some l) : r.val = 0 := by
  simp only [TcCommit.target, Option.ite_none_right_eq_some, Option.some.injEq] at h
  omega

private theorem target_of {c a : Nat} {r : Fin 16} (h : r.val = 0) :
    TcCommit.target ⟨.one, ⟨.shared, c, a⟩, 1, c, 1⟩ r = some ⟨.shared, c, a⟩ := by
  simp [TcCommit.target, h]

/-- **The arrival of the final commit is enabled to the exit**: the poll of `o_final` that
every default lane of the exited CTA makes observes it. -/
theorem final_enabled (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) {g k sp r}
    (he : X.get (g, k) = some ⟨2553, .tc (.commit sp)⟩) (hr : r.val = 0)
    (hx : CtaExited L X (g / L.block)) :
    SharedEnabled L kernel Assumptions.all X (g / L.block) (.async (g, k) (.tcNotify r)) := by
  have hg := V5.Frame.lt_of_get hX he
  have hc : g / L.block < L.grid :=
    Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hcd : g / L.block * L.block / L.block = g / L.block :=
    Nat.mul_div_cancel _ (by rw [hp.block]; omega)
  obtain ⟨jw, kx, l, q, ac, sc, hjk, hown, hpoll⟩ := final_wait hp hX hf hc hx
  obtain ⟨ic, spi, rank, hgc, hti, hrk, hobs⟩ := Tmem.poll_observes hp hX hf rows init hpoll
  rw [hcd] at hgc hrk hobs hti
  obtain ⟨ev, mem, won⟩ := Mma.Export.elected hp hX hf he (fun _ => nofun)
    (by change 2553 ∈ _; decide)
  have lead := Protocol.KV.leader_eq hX hg ⟨ev, (List.take_sublist k _).subset mem, won⟩
  rw [Mma.Export.commit_warp hp hX hf he] at lead
  rw [lead] at hgc hrk hobs
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hki : ic = k := by
    rcases Nat.lt_trichotomy ic k with h | h | h
    · exact absurd hgc (Mma.Export.final_first hp hX hf words he ic h spi)
    · exact h
    · exact absurd he (Mma.Export.final_first hp hX hf words hgc k h sp)
  subst hki
  obtain ⟨off, rfl, -⟩ := Mma.Export.commit hp hX hf (Mma.Export.commit_warp hp hX hf he) hgc
  have hrank : rank = r := Fin.ext ((target_zero hti).trans hr.symm)
  subst hrank
  have := observed_enabled hX hobs (by simpa [hcd] using hx)
  simpa [hcd] using this

/-- **The arrival of a selected commit is performed whenever the next one's is** (the
assumption `commitOrder`). -/
private theorem performed (hX : Consistent L kernel Assumptions.all m X) {g j j' pc : Nat}
    {sp : TcCommit.Spec} {r : Fin 16} (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
    (hs : Assumptions.commitOrderSites.contains pc = true) (hjj : j < j')
    (hc : ∃ s, X.Commit (g, j') s) (hk : ∀ k, j < k → k < j' → ¬ ∃ s, X.Commit (g, k) s)
    (hr : r ∈ X.tcNotified (g, j')) : r ∈ X.tcNotified (g, j) :=
  hX.asm Assumptions.commitOrder (by simp [Assumptions.all]) g j j' pc sp r he hs hjj hc hk hr

/-- **The arrival of every commit of an exited CTA is enabled to an exit of the CTA**, by
induction on the commits left in the lane. -/
theorem commit_enabled (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (hS : ScoreObserved L X) :
    ∀ (n g k pc : Nat) (sp : TcCommit.Spec) (r : Fin 16) (l : Loc),
      (X.tr g).length - k ≤ n → X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ →
      TcCommit.target sp r = some l → CtaExited L X (g / L.block) →
        SharedEnabled L kernel Assumptions.all X (g / L.block) (.async (g, k) (.tcNotify r)) := by
  intro n
  induction n with
  | zero =>
    intro g k pc sp r l hn he
    have := len_of_get he
    simp only at this
    omega
  | succ n ih =>
    intro g k pc sp r l hn he htg hx
    obtain ⟨off, rfl, site⟩ := Mma.Export.commit hp hX hf (Mma.Export.commit_warp hp hX hf he) he
    have hr := target_zero htg
    have selected : (pc = 2546 ∨ pc = 2548) →
        SharedEnabled L kernel Assumptions.all X (g / L.block) (.async (g, k) (.tcNotify r)) := by
      intro sel
      obtain ⟨j, hj, sp', hj'⟩ := Mma.Export.later_final hp hX hf he sel hx
      have hex : ∃ q, k < q ∧ ∃ s', X.Commit (g, q) s' := ⟨j, hj, sp', 2553, hj'⟩
      classical
      obtain ⟨hkk, s', pc', hget'⟩ := Nat.find_spec hex
      have hnext : ∃ s, X.Commit (g, Nat.find hex) s := ⟨s', pc', hget'⟩
      have hmin : ∀ q, k < q → q < Nat.find hex → ¬ ∃ s, X.Commit (g, q) s :=
        fun q hq hq' ⟨s2, hs2⟩ => Nat.find_min hex hq' ⟨hq, s2, hs2⟩
      obtain ⟨off', rfl, -⟩ := Mma.Export.commit hp hX hf
        (Mma.Export.commit_warp hp hX hf hget') hget'
      have hlen : (X.tr g).length - Nat.find hex ≤ n := by
        have := len_of_get hget'
        simp only at this
        omega
      have next := ih g _ pc' _ r _ hlen hget' (target_of hr) hx
      have hs : Assumptions.commitOrderSites.contains pc = true := by
        rcases sel with rfl | rfl <;> decide +kernel
      have hp0 := performed hX he hs hkk hnext hmin next.1
      have hn : CommitNext Assumptions.all X (.async (g, k) (.tcNotify r))
          (.async (g, Nat.find hex) (.tcNotify r)) :=
        ⟨rfl, rfl, hkk, hp0, next.1, ⟨pc, _, he, by rcases sel with rfl | rfl <;> decide +kernel⟩,
          hnext, hmin⟩
      exact SharedEnabled.of_commit_next hn next
    rcases site with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨h, j, acq, ws, hhc, hw⟩ := hS g k _ r l he htg hx
      have := observed_enabled hX hw (by simpa [hhc] using hx)
      simpa [hhc] using this
    · exact selected (Or.inl rfl)
    · exact selected (Or.inr rfl)
    · exact final_enabled hp hX hf rows init he hr hx

/-- **`CommitFinished`**: the arrival of a commit completes before an exit of its CTA, given the
observation of every score commit. -/
theorem commit_finished (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (hS : ScoreObserved L X) : CommitFinished L kernel Assumptions.all X := by
  rintro ⟨g, k⟩ sp rank l ⟨pc, he⟩ htg hx
  exact (commit_enabled hp hX hf rows init hS _ g k pc sp rank l le_rfl he htg hx).finished

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Life.Mma -/

section

public section

/-! # An MMA finishes before its CTA exits

Every MMA of a CTA is before the CTA's one final commit, which tracks it (`TracksMma`). The final
commit's arrival is observed by the poll of `o_final` that every default lane makes before its
exit (`exit_poll`, `Tmem.poll_observes`). The poll is a canonical spin that resumes the lane's
exit, so the MMA's completion precedes the exit. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.AsyncCopy PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem issue_pc {pc : Nat}
    (h : (∃ j : Fin 8, pc = Lib.qkIssue j) ∨ ∃ j : Fin 8, pc = Lib.pvIssue j) :
    pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,2530,2533,2535,2537,2539,2541,2543,2545] := by
  rcases h with ⟨j,h⟩ | ⟨j,h⟩ <;> subst h <;> fin_cases j <;> decide

/-- **`MmaFinished`**: the completion of an MMA precedes an exit of its CTA, once the CTA exited. -/
theorem mma_finished (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (base : Iface.BaseRead L X) : MmaFinished L kernel Assumptions.all X := by
  intro i d s acc mask hmi hx
  obtain ⟨y0, i0⟩ := i
  obtain ⟨pc0, he⟩ := hmi
  have hg := V5.Frame.lt_of_get hX he
  have hc : y0 / L.block < L.grid :=
    Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hcd : y0 / L.block * L.block / L.block = y0 / L.block :=
    Nat.mul_div_cancel _ (by rw [hp.block]; omega)
  obtain ⟨jw, kx, l, q, ac, sc, hjk, hown, hpoll⟩ := final_wait hp hX hf hc hx
  obtain ⟨-, -, pcx, hkh⟩ := id hown
  obtain ⟨ic, spi, rank, hgc, hti, hrk, hobs⟩ := Tmem.poll_observes hp hX hf rows init hpoll
  obtain ⟨lead, -⟩ := Tmem.mma_leader hp hX hf he
  rw [hcd, lead] at hgc hrk hobs
  rw [hcd] at hti
  obtain ⟨-, -, -, bb, hcol⟩ := Mma.Export.columns hp hX hf (fun h1 h2 h3 => base h1 h2 h3) he
  have issue := issue_pc (by
    rcases hcol with ⟨j,h,-⟩ | ⟨j,h,-⟩ <;> [exact .inl ⟨j,h⟩; exact .inr ⟨j,h⟩])
  have hj := Mma.Export.mma_before_final hp hX hf (fun h => Protocol.Shared.role_bytes hp hX h)
    hgc he issue
  have htr : TracksMma X (y0,i0) (y0,ic) := ⟨rfl, hj, .inl ⟨d,s,acc,mask,pc0,he⟩, spi, 2553, hgc⟩
  have hobs' : AsyncObserved X (y0,i0) .mmaDone (_, jw) true .cta :=
    ⟨_, _, ⟨(y0,ic), spi, rank, rfl, htr, ⟨2553, hgc⟩, hti, hrk⟩, hobs⟩
  obtain ⟨ex, hsp⟩ := (Lib.poll_site hX hpoll).2
  have hres : Resumes kernel X (_, jw) (_, kx) :=
    Resumes.of_spin hpoll hsp rfl hjk (len_of_get hkh)
  obtain ⟨hd, hcb⟩ := CompletedBefore.of_observesMma hX.tcCommit hobs'
    (.single (DepStep.of_resumes L hres))
  exact SharedFinished.of_completedBefore hd hown hcb

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Life.Use -/

section

public section

/-! # Every use of a CTA's shared memory is of the issuer's CTA, and finished with the CTA

`life_own`: each of the six forms of `SharedUse` (an access, an action on an mbarrier, a commit's
issue, a tensor load's write, a tensor store's read, the completing stage of an operation) names
the CTA of the issuing lane. `life_async`: an asynchronous use is finished once its CTA exited,
from the finish of the tensor loads, the MMAs and the commits. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.AsyncCopy

/-- A thread instruction that uses shared memory is no exit. -/
private theorem sharedUse_thread_event {L : Launch} {X : Execution} {e : EvId} {c : Nat}
    (h : SharedUse L X (.thread e) c) : ∃ ev, X.get e = some ev ∧ ∀ pc, ev ≠ ⟨pc, .exit⟩ := by
  rcases h with ⟨-, ⟨a, w, hi, -⟩ | ⟨addr, act, ho⟩⟩ | ⟨i, s, he, ⟨pc, hc⟩, -⟩ | ⟨_, _, _, _, _, _,
      he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    all_goals exact ⟨_, he, fun _ h => by cases h⟩
  · exact objectAction_thread ho
  · cases he
    exact ⟨_, hc, fun _ h => by cases h⟩
  · cases he
  · cases he
  · cases he


variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A cluster has one CTA.** -/
theorem cluster_eq (hp : Pre Q L m) {c owner : Nat} (h : CtaInCluster L c owner) :
    owner = c := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  obtain ⟨hc, ho, hcl⟩ := h
  rw [Launch.clusterOfCta_unit hs (hp.nclusters ▸ hc),
    Launch.clusterOfCta_unit hs (hp.nclusters ▸ ho)] at hcl
  exact hcl.symm

private theorem no_copy {i : EvId} {s : AsyncCopy.Spec}
    (hX : Consistent L kernel Assumptions.all m X) (h : X.Copy i s) : False := by
  obtain ⟨_, he⟩ := h
  exact Lib.no_copy hX he

private theorem no_arrive {i : EvId} {l : Loc} {n : Bool}
    (hX : Consistent L kernel Assumptions.all m X) (h : X.AsyncArrive i l n) : False := by
  obtain ⟨_, he⟩ := h
  exact Lib.no_asyncArrive hX he

private theorem no_clc {i : EvId} {s : Clc.Spec} {t : List Nat}
    (hX : Consistent L kernel Assumptions.all m X) (h : X.ClcIssue i s t) : False := by
  obtain ⟨_, he⟩ := h
  exact Lib.no_clc hX he

section
variable (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
  (rows : MbarRows Q L X) (base : Iface.BaseRead L X)
include hp hX hf rows base

/-- **Every use of shared memory is of the issuing lane's CTA.** -/
theorem life_own {e} {c : Nat} (huse : SharedUse L X e c) : c = e.issuer.1 / L.block := by
  have hmb : ∀ {i : EvId} {ev : Event} {l : Loc}, X.get i = some ev → RowCert.MbarOf ev l →
      l.cta = i.1 / L.block := fun he hm => mbar_own rows (V5.Frame.lt_of_get hX he) he hm
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, hc, hgrp⟩ | ⟨i, address, s, x, y, k, rfl, hi, hsl, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, q, rfl, hfin, hsu⟩
  · exact hcta.symm.trans (intent_own hp hX hf hint hsp)
  · have hsrc := objectAction_source (r := (⟨e, act, { state := none }, none⟩ :
      MBarrier.Record _)) hact
    cases hsrc with
    | @init g j pc n hid he ha' => subst hid; exact hmb he rfl
    | @inval g j pc hid he ha' => exact (Lib.no_inval hX he).elim
    | @arrive g j pc tx n rel sc hid he ha' => subst hid; exact hmb he rfl
    | @wait g j pc q ok acq sc hid he ha' => subst hid; exact hmb he rfl
    | @increment g j pc hid he ha' => exact (Lib.no_asyncArrive hX he).elim
    | @tensor i pc a sp hid he hm ha' => subst hid; exact hmb he hm
    | @arriveOn i pc m' noinc hid he hm hn ha' => exact (Lib.no_asyncArrive hX he).elim
    | @bulk i pc s hid he hc hn ha' => exact (Lib.no_copy hX he).elim
    | @commit i pc sp rank hid he htg ha' => subst hid; exact hmb he ⟨rank, htg⟩
    | @clc i pc sp tg c' hid he hm htg ha' => exact (Lib.no_clc hX he).elim
  · exact (cluster_eq hp hgrp.1).symm ▸ rfl
  · obtain ⟨pc, he⟩ := hi
    exact hcta.symm.trans (tensor_base hX he)
  · obtain ⟨pc, he⟩ := hi
    exact (Lib.no_tensorStore hX he).elim
  · rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ | ⟨l, noinc, hao, rfl⟩ |
      ⟨-, rfl⟩ | ⟨s, tg, c', hcl, -, rfl⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, -, rfl⟩ |
      ⟨s, rank, l, hcm, htg, rfl⟩
    · exact (no_copy hX hcopy).elim
    · exact (no_copy hX hcopy).elim
    · exact (no_arrive hX hao).elim
    · rcases hsu with ⟨d, s, acc, mask, hmi, hlh⟩ | ⟨cp, hcpi, hc⟩
      · obtain ⟨g, k⟩ := i
        obtain ⟨pc, he⟩ := hmi
        obtain ⟨-, h1, h2, -⟩ := Mma.Export.columns hp hX hf (fun h1 h2 h3 => base h1 h2 h3) he
        rcases hlh with h | h
        · exact h.trans h1
        · exact h.trans h2
      · exact (Lib.no_cp hX _ _ hcpi).elim
    · exact (no_clc hX hcl).elim
    · obtain ⟨address, s', hti', -, hcta⟩ := hsu
      obtain ⟨pc, he⟩ := hti'
      exact hcta.symm.trans (hmb he rfl)
    · exact hsu.elim
    · obtain ⟨s', m', ⟨pc, he⟩, htg', hcta⟩ := hsu
      exact hcta.symm.trans (hmb he ⟨rank, htg'⟩)

omit hp hf rows base in
/-- **A tensor load's destination byte finishes with its arrival.** -/
private theorem load_byte_finished {i : EvId} {address x y k : Nat} {sp : TensorCopy.Spec}
    (hi : X.TensorIssue i address sp) (hSlot : (TensorTransfer.slotAt sp.descriptor x y k).isSome)
    {c : Nat} (hn : SharedFinished L kernel Assumptions.all X (.async i (.notify .load)) c) :
    SharedFinished L kernel Assumptions.all X (.async i (.write (.load x y k))) c := by
  obtain ⟨o, ho, hnote⟩ := hn.1
  obtain ⟨⟨mapAddr, hi'⟩, hCopy, _⟩ := hX.tensor i o ho
  have hSpec := (Kind.tensorIssue.inj (congrArg Event.kind
    (Option.some.inj (hi.choose_spec.symm.trans hi'.choose_spec)))).2
  rw [hSpec] at hSlot
  obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hSlot
  obtain ⟨value, hv⟩ := hCopy.complete hnote slot
  have hp : X.AsyncPresent i (.write (.load x y k)) := ⟨o, slot, value, ho, hs, hv⟩
  exact SharedFinished.of_stage (j := i) (q := .notify .load) hp
    (.inr ⟨rfl, rfl, rfl, rfl, hp, hn.1⟩) hn

/-- **Every asynchronous use finishes before an exit of an exited CTA**, from the finish of the
tensor loads' arrivals, the MMAs and the commits' arrivals. -/
theorem life_async (hld : LoadNotified L kernel Assumptions.all X)
    (hmma : MmaFinished L kernel Assumptions.all X)
    (hcom : CommitFinished L kernel Assumptions.all X) {i : EvId} {p : AsyncCopy.Part} {c : Nat}
    (huse : SharedUse L X (.async i p) c) (hx : CtaExited L X c) :
    SharedFinished L kernel Assumptions.all X (.async i p) c := by
  have hc : c = i.1 / L.block := life_own hp hX hf rows base huse
  subst hc
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨j, s, he, -⟩ | ⟨j, address, s, x, y, k, he, hi, hsl, -⟩ | ⟨j, address, s, he, hi, -⟩ |
      ⟨j, q, he, hfin, hsu⟩
  · cases w
    · rcases Lib.read_intents hX hint with ⟨_, _, _, h, _⟩ | ⟨i', isB, j, h, foot⟩ |
        ⟨i', x, y, z, addr, sp, h, -, loc, -⟩
      · cases h
      · obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .mmaRead isB j := by
          injection h with h1 h2
          exact ⟨h1, h2⟩
        rcases foot with ⟨d, s, acc, mask, hmi, -⟩ | ⟨cp, k, cta, hcp, -⟩
        · have hf' := hmma i d s acc mask hmi hx
          exact SharedFinished.of_stage (j := i) (q := .mmaDone) hpres
            (.inr ⟨rfl, rfl, rfl, hpres, hf'.1⟩) hf'
        · exact (Lib.no_cp hX i cp hcp).elim
      · exact absurd hsp (by rw [Protocol.Alloc.tensor_read_space loc]; nofun)
    · rcases Lib.write_intents hX hint with ⟨_, _, _, h, _⟩ |
        ⟨i', x, y, z, addr, sp, h, hi, byte, -⟩
      · cases h
      · obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .write (.load x y z) := by
          injection h with h1 h2
          exact ⟨h1, h2⟩
        simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at byte
        obtain ⟨slot, hs, -⟩ := byte
        exact load_byte_finished hX hi (Option.isSome_iff_exists.mpr ⟨_, hs⟩)
          (hld i addr sp hi hx)
  · have hsrc := objectAction_source (r := (⟨.async i p, act, { state := none }, none⟩ :
      MBarrier.Record _)) hact
    cases hsrc with
    | @init g j pc n hid he ha' => cases hid
    | @inval g j pc hid he ha' => cases hid
    | @arrive g j pc tx n rel sc hid he ha' => cases hid
    | @wait g j pc q ok acq sc hid he ha' => cases hid
    | @increment g j pc hid he ha' => cases hid
    | @tensor i' pc a sp hid he hm ha' =>
      obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .notify .load := by
        injection hid with h1 h2
        exact ⟨h1, h2⟩
      exact hld i a sp ⟨pc, he⟩ hx
    | @arriveOn i' pc m' noinc hid he hm hn ha' => exact (Lib.no_asyncArrive hX he).elim
    | @bulk i' pc s hid he hc hn ha' => exact (Lib.no_copy hX he).elim
    | @commit i' pc sp rank hid he htg ha' =>
      obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .tcNotify rank := by
        injection hid with h1 h2
        exact ⟨h1, h2⟩
      exact hcom i sp rank _ ⟨pc, he⟩ htg hx
    | @clc i' pc sp tg c' hid he hm htg ha' => exact (Lib.no_clc hX he).elim
  · cases he
  · obtain ⟨rfl, rfl⟩ : i = j ∧ p = .write (.load x y k) := by
      injection he with h1 h2
      exact ⟨h1, h2⟩
    exact load_byte_finished hX hi hsl (hld i address s hi hx)
  · obtain ⟨pc, hti⟩ := hi
    exact (Lib.no_tensorStore hX hti).elim
  · obtain ⟨rfl, rfl⟩ : i = j ∧ p = q := by
      injection he with h1 h2
      exact ⟨h1, h2⟩
    rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ | ⟨l, noinc, hao, rfl⟩ |
      ⟨htc, rfl⟩ | ⟨s, tg, c', hcl, -, rfl⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, hts, rfl⟩ |
      ⟨s, rank, l, hcm, htg, rfl⟩
    · exact (no_copy hX hcopy).elim
    · exact (no_copy hX hcopy).elim
    · exact (no_arrive hX hao).elim
    · rcases htc with ⟨d, s, acc, mask, hmi⟩ | ⟨cp, hcpi⟩ | ⟨sh, hsh⟩
      · exact hmma i d s acc mask hmi hx
      · exact (Lib.no_cp hX i cp hcpi).elim
      · exact (Tmem.no_shift hX i sh hsh).elim
    · exact (no_clc hX hcl).elim
    · exact hld i a s hti hx
    · obtain ⟨pc, hti⟩ := hts
      exact (Lib.no_tensorStore hX hti).elim
    · exact hcom i s rank l hcm htg hx

/-- **No use of a CTA's shared memory is unsafe**, from the finish of the tensor loads' arrivals,
the MMAs and the commits' arrivals. -/
theorem no_sharedLifetime (hld : LoadNotified L kernel Assumptions.all X)
    (hmma : MmaFinished L kernel Assumptions.all X)
    (hcom : CommitFinished L kernel Assumptions.all X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  V5.sharedLifetime_of_cta_local (fun _ _ huse => life_own hp hX hf rows base huse)
    fun e c huse hx => by
      rcases e with i | ⟨i, p⟩
      · obtain ⟨ev, he, hne⟩ := sharedUse_thread_event huse
        exact SharedFinished.of_thread (fun g hg => hX.outside g hg) he hne
          (life_own hp hX hf rows base huse).symm hx
      · exact life_async hp hX hf rows base hld hmma hcom huse hx

end

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Life.Loads -/

section

public section

/-! # A tensor load's arrival finishes before its CTA exits

The kernel's tensor loads (the prologue's preloads and the loader's copies) complete on `kv_ready`
of their CTA, which the MMA warp polls for every block. A load whose CTA exited is observed by a
successful poll of its mbarrier by a lane of the CTA (`LoadObserved`), and an observed update
finishes before the polling lane's exit (`observed_finished`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.MbarRing PTX.AsyncCopy

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **Every tensor load of an exited CTA is observed** by a successful poll of its mbarrier by a
lane of the CTA. -/
@[expose] def LoadObserved (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc a s, X.get (g, k) = some ⟨pc, .tensorIssue a s⟩ → CtaExited L X (g / L.block) →
    ∃ h j acq ws, h / L.block = g / L.block ∧
      WaitObserves X (.async (g, k) (.notify .load)) (h, j) s.mbar acq ws

/-- **`LoadNotified`** from the observation of every tensor load. -/
theorem load_notified (hX : Consistent L kernel Assumptions.all m X) (hobs : LoadObserved L X) :
    LoadNotified L kernel Assumptions.all X := by
  rintro ⟨g, k⟩ a s ⟨pc, he⟩ hx
  obtain ⟨h, j, acq, ws, hhc, hw⟩ := hobs g k pc a s he hx
  have := observed_finished hX hw (by simpa [hhc] using hx)
  simpa [hhc] using this


/-- The ready polls of the MMA warp's leader number the visits of its poll rounds. -/
private theorem ready_visits {Q : Params} {c y : Nat} (rows : MbarRows Q L X)
    (hy : y < L.threads) (warp : y % L.block / 32 = 7) (cta : y / L.block = c) (σ : Fin 3) :
    V5.okPolls (KV.Ring.ready.obj L c σ) (X.tr y) =
      (V5.pollRound 2462 (X.tr y) + 2 - σ.val) / 3 := by
  have := KV.poll_count (r := .ready) rows hy warp σ (X.tr y).length
  rw [cta, List.take_length] at this
  rw [this]
  simp only [KV.Ring.start, KV.Ring.site, MbarRow.roundAt, List.take_length, KV.visits]
  have := σ.isLt
  omega

/-- **Every tensor load of an exited CTA is observed** by the poll of `kv_ready` of the MMA warp's
leader with as many earlier polls as the copy's use of the slot: the leader polled every block. -/
theorem load_observed {Q : Params} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (hu : NoUbOutside L X) : LoadObserved L X := by
  intro g k pc a s he hx
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨c, hcg⟩ : ∃ c, g / L.block = c := ⟨_, rfl⟩
  have hc : c < L.grid :=
    hcg ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  obtain ⟨hy, cy, wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7 < 8)
  obtain ⟨-, -, w6⟩ := KV.leader_warp (X := X) hp hc (by decide : 6 < 8)
  rw [hcg] at hx ⊢
  obtain ⟨σ, bar0⟩ : ∃ σ : Fin 3, s.mbar = Iface.kvReadyLoc L (g / L.block) σ := by
    rcases Lib.tensor_issue_site hX he with pre | wk
    · obtain ⟨σ, bar, -⟩ := Prologue.Export.preload_dest hp hX he pre
      exact ⟨σ, bar⟩
    · obtain ⟨σ, bar, -⟩ := Loader.Export.copy_dest hp hX hf he wk
      exact ⟨σ, bar⟩
  have hm : s.mbar = KV.Ring.ready.obj L c σ := by rw [bar0, hcg]; rfl
  obtain ⟨pcx, hl⟩ := hx _ hy cy
  rw [List.getLast?_eq_getElem?] at hl
  have polls := Mma.Export.exited_polls hp hX hf (fun h => Protocol.Shared.role_bytes hp hX h) hu wy
    (show X.get (KV.leader L X c 7, (X.tr (KV.leader L X c 7)).length - 1) = _ from hl)
  rw [cy] at polls
  have whole : V5.pollRound 2462 ((X.tr (KV.leader L X c 7)).take
      ((X.tr (KV.leader L X c 7)).length - 1)) ≤ V5.pollRound 2462 (X.tr (KV.leader L X c 7)) :=
    (List.take_sublist _ _).countP_le
  have total := ready_visits rows hy wy cy σ
  have H := KV.ready_slot hp hX hf rows init hc σ
  have pre3 : Iface.preloadCount Q L c ≤ 3 := Nat.min_le_left ..
  have preb : Iface.preloadCount Q L c ≤ Lib.blocksOf Q L c := by
    exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
  have σlt := σ.isLt
  have use : SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g, k) <
      V5.okPolls (KV.Ring.ready.obj L c σ) (X.tr (KV.leader L X c 7)) := by
    rw [total]
    rcases H.issue he hm with ⟨hcp, -⟩ | ⟨hδ, i, hi⟩
    · have warp6 : g % L.block / 32 = 6 := by
        rw [show g = KV.leader L X c 6 from hcp]; exact w6
      obtain ⟨site, pos, cnt, hσ⟩ := Loader.Export.copy_count hp hX hf he warp6 bar0
      have blk := Loader.Export.copy_block hp hX hf he site
      have idx := Iface.copyIndex_lt site
      rw [hcg] at cnt hσ blk
      rw [hm] at cnt
      have cu : SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g, k) ≤
          ((X.tr g).take k).countP (issuesTo (KV.Ring.ready.obj L c σ)) / 8 +
            KV.preload Q L c σ := by
        unfold SingleTmaRing.copyUse
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
      refine lt_of_le_of_lt cu ?_
      rw [cnt]
      simp only [Iface.ringVisits, KV.preload] at *
      by_cases hs : σ.val < Iface.preloadCount Q L c <;> simp only [hs, ite_true, ite_false] <;>
        omega
    · have zero : SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (g, k) = 0 := by
        simp [SingleTmaRing.copyUse, hδ, hi]
      have one : KV.preload Q L c σ = 1 := hδ
      rw [zero]
      simp only [KV.preload] at one
      split_ifs at one; omega
  obtain ⟨pcw, p, acq, sc, get, cnt⟩ := MbarRing.Poll.nth_spec (X := X)
    (m := KV.Ring.ready.obj L c σ) (g := KV.leader L X c 7) use
  obtain ⟨n, m', hn, hw⟩ := SingleTmaRing.copy_observed hX KV.slot_fits H he hm get cnt
  obtain ⟨rfl, o, a', -, ⟨pc', hi'⟩, hmb, -⟩ :
      n = .async (g, k) (.notify .load) ∧ NotifyOn X (g, k) .load m' := hn
  rw [he] at hi'
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj (congrArg Event.kind (Option.some.inj hi'))
  exact ⟨KV.leader L X c 7, _, true, sc, cy, hmb ▸ hw⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Life.Scores -/

section

public section

/-! # A score commit of an exited CTA is observed

The commit (pc 2499) is the elected lane's, to score slot `s` with `u` earlier commits to it.
Lane zero of the CTA exited, so it polled every block's score slot (`Softmax.Export.exited_polls`):
it made a poll with `u` earlier polls of the slot, which observes the commit with `u` earlier
commits (`Notify.Obj.observes`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Life
open PTX PTX.MbarRing PTX.AsyncCopy
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every score commit of an exited CTA is observed** by a score poll of its lane zero. -/
theorem score_observed (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (zero : ∀ c, NoUbLane X (c * L.block)) : ScoreObserved L X := by
  intro g k sp rank l he ht hx
  have hg := V5.Frame.lt_of_get hX he
  have warp := Mma.Export.commit_warp hp hX hf he
  obtain ⟨c, hcg⟩ : ∃ c, g / L.block = c := ⟨_, rfl⟩
  have hc : c < L.grid :=
    hcg ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hz : c * L.block < L.threads := by
    simp only [Launch.threads, hp.block] at *; omega
  have hzc : c * L.block / L.block = c := Nat.mul_div_cancel _ (by rw [hp.block]; omega)
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨ev, mem, won⟩ := Mma.Export.elected hp hX hf he (fun _ => nofun)
    (by change 2499 ∈ _; decide)
  have lead := KV.leader_eq hX hg ⟨ev, (List.take_sublist k _).subset mem, won⟩
  rw [warp, hcg] at lead
  obtain ⟨pos, le, pv⟩ := Mma.Export.score_polls hp hX hf warp he
  obtain ⟨off, rfl, site⟩ := Mma.Export.commit hp hX hf warp he
  rw [hcg] at he ht le
  obtain ⟨-, hoff⟩ : 2499 = 2499 ∧ off =
      Iface.sReady ⟨(V5.pollRound 2462 ((X.tr g).take k) - 1) % 2, by omega⟩ := by
    rcases site with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals omega
  generalize hs : (⟨(V5.pollRound 2462 ((X.tr g).take k) - 1) % 2, by omega⟩ : Fin 2) = s at hoff
  have obj : (⟨.one, ⟨.shared, c, L.sharedBase + off⟩, 1, c, 1⟩ : TcCommit.Spec).mbar =
      (Scalar.Object.score s).loc L c := by rw [hoff]; rfl
  have ht' := ht
  simp only [TcCommit.target, Option.ite_none_right_eq_some, Option.some.injEq] at ht'
  obtain ⟨h1, h2⟩ := ht'
  have hr : rank.val = 0 := by omega
  rw [hr, Nat.add_zero] at h2
  subst h2
  have u_le := Scalar.score_commits (s := s) hp hX hf rows words hg warp hcg he obj
  have prob := Scalar.count rows hg (Scalar.Object.prob s) k
  simp only [MbarRow.roundAt, Scalar.Object.pc, hcg, pv] at prob
  rw [hcg] at hx
  obtain ⟨pcx, hl⟩ := hx _ hz hzc
  rw [List.getLast?_eq_getElem?] at hl
  have polls := Softmax.Export.exited_polls hp hX hf (zero c) hz (by simp [hp.block])
    (show X.get (c * L.block, (X.tr (c * L.block)).length - 1) = _ from hl)
  rw [hzc] at polls
  have whole : V5.pollRound 1257 ((X.tr (c * L.block)).take ((X.tr (c * L.block)).length - 1)) ≤
      V5.pollRound 1257 (X.tr (c * L.block)) := (List.take_sublist _ _).countP_le
  have total := Scalar.count rows hz (Scalar.Object.score s) (X.tr (c * L.block)).length
  simp only [MbarRow.roundAt, Scalar.Object.pc, hzc, List.take_length] at total
  have lt : ((X.tr g).take k).countP (commitsTo ((Scalar.Object.score s).loc L c)) <
      V5.okPolls ((Scalar.Object.score s).loc L c) (X.tr (c * L.block)) := by
    rw [total]
    have : s.val = (V5.pollRound 2462 ((X.tr g).take k) - 1) % 2 := by rw [← hs]
    simp only [Scalar.Object.visits, Scalar.Object.width, Scalar.Object.index] at *
    omega
  have O := Scalar.notification hp hX hf rows init (c := c) (.inl ⟨s, rfl⟩)
  have R := Reach.notify_reach hX O fun n hn =>
    (Scalar.goals_all hp hX hf rows init words c hc n hn).2.1 s
  obtain ⟨pcw, p, acq, sc, get, cnt⟩ := MbarRing.Poll.nth_spec (X := X)
    (m := (Scalar.Object.score s).loc L c) (g := c * L.block) lt
  obtain ⟨i, pc', sp', rank', hget, hm', ht', hcnt, hrk, hobs⟩ := O.observes hX R get
    (by simpa using cnt)
  rw [lead] at hget hcnt hobs
  have hk : i = k := by
    have a := KV.position_at hget (f := commitsTo ((Scalar.Object.score s).loc L c))
      (by simp [commitsTo, hm'])
    have b := KV.position_at he (f := commitsTo ((Scalar.Object.score s).loc L c))
      (by simpa [commitsTo] using obj)
    rw [hcnt] at a
    exact a.symm.trans b
  subst hk
  have hsp := TcKind.commit.inj (Kind.tc.inj (congrArg Event.kind (Option.some.inj
    (he.symm.trans hget))))
  subst hsp
  have hl : (Scalar.Object.score s).loc L c = ⟨.shared, c, L.sharedBase + off⟩ := by
    rw [hoff]; rfl
  rw [hl] at ht' hobs
  obtain rfl : rank' = rank := Notify.rank_eq ht' ht
  exact ⟨c * L.block, _, acq, sc, hzc.trans hcg.symm, hobs⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Life

end
end

/-! ## Protocol.Tmem.PHandoff -/

section

public section

/-! # The unit handoff of a probability slot

Lane zero's publication on a slot is observed by the elected MMA lane's poll: the handoff from the
one producer to the one consumer, from the reuse paths (`Scalar.goals_all`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The probability slot's handoff from lane zero to the elected MMA lane.** -/
public theorem prob_handoff (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) {c : Nat} (hc : c < L.grid) (s : Fin 2) :
    UnitHandoff L X ((Object.prob s).loc L c) (fun g => ∃ _ : Fin 1, g = c*L.block)
      (fun h => h = KV.leader L X c 7) 0 := by
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have hz : c*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : c*L.block/L.block = c := by simp [hp.block]
  refine Unit.Obj.handoff hX (probability hX rows init (c := c) s)
    (cons := fun h => h = KV.leader L X c 7) ?_ ?_ ?_
  · rintro h rfl
    exact Reach.unit_reach hX (probability hX rows init (c := c) s)
      (fun n hn => (goals_all hp hX hf rows init words c hc n hn).1 s)
  · intro h j pc p acq sc hh get
    subst hh
    rcases prob_use rows hy get rfl with kd|⟨q,ok,kd⟩|⟨-,kd⟩
    · cases kd
    · obtain ⟨-,-,-,h,-⟩ := Kind.wait.inj kd
      exact h
    · cases kd
  · intro a h i j pc pc' p acq sc sc' hh geta getw
    subst hh
    have lw := V5.Frame.lt_of_get hX getw
    rcases prob_use rows hz geta rfl with kd|⟨q,ok,kd⟩|⟨-,kd⟩
    · cases kd
    · cases kd
    rcases prob_use rows lw getw rfl with kd'|⟨q,ok,kd'⟩|⟨-,kd'⟩
    · cases kd'
    · obtain ⟨-,-,-,-,rfl⟩ := Kind.wait.inj kd'
      obtain ⟨-,-,-,-,rfl⟩ := Kind.arrive.inj kd
      exact ⟨⟨hz,lw,by rw [cz,cy]⟩,lw,hz,by rw [cz,cy]⟩
    · cases kd'

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Tmem.PeerBar -/

section

public section

/-! # A mandatory rendezvous of one data lane has a peer of the same round in every other

The rendezvous is a counted barrier of the four data warps: every data lane of the CTA that has not
exited meets it at the same barrier-zero ordinal. By the barrier schedule (`Uniform`) the peer is at
the same mandatory rendezvous of the same round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem exit_site (pc : Nat) (h : pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012) :
    Lib.afterFinal pc = 0 ∧ Lib.finalSync pc = false := by
  rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

/-- **A mandatory rendezvous of a data lane that has passed it has a peer of the same round in
every other data lane of its CTA.** -/
public theorem peer_bar (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) {t jb h pc c}
    (hpc : pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012)
    (bar : X.get (t,jb) = some ⟨pc,.bar 0 c .sync⟩) (passed : jb+1 < (X.tr t).length)
    (lt : t%L.block < 128) (lh : h%L.block < 128) (cta : h/L.block = t/L.block) :
    ∃ ih c', X.get (h,ih) = some ⟨pc,.bar 0 c' .sync⟩ ∧ barOrdinal X h ih = barOrdinal X t jb ∧
      V5.pollRound 1257 ((X.tr h).take ih) = V5.pollRound 1257 ((X.tr t).take jb) ∧
      V5.pollRound 2239 ((X.tr h).take ih) = V5.pollRound 2239 ((X.tr t).take jb) := by
  obtain ⟨early,other⟩ := exit_site pc hpc
  obtain ⟨ih,p',c',hb,ord⟩ := data_arrival hp hX (show X.IsBarrier (t,jb) 0 c pc from bar)
    passed lt lh cta (fun k p ex => exit_ordinal hp hX bar (fun _ => nofun) early other ex lt lh
      cta.symm)
  have hb2 : X.get (h,ih) = some ⟨p',.bar 0 c' .sync⟩ := hb
  have isb := Protocol.Bar.zero_count_isBar hp hX hf safe cta lh lt hb2 bar ord
  have pcs : p' = pc := Protocol.Bar.data_bar_agree hp hX hf safe cta lh lt hb2 bar
    (by simp [Execution.isBar]) (by simp [Execution.isBar]) isb
  subst pcs
  have uni := rescale_agree hp hX hf safe bar (fun _ => nofun) early other lt
  have visits := visits_equal hp hX bar hb2 cta lh ord
    (fun a ca la n' hn' => uni a t ca la rfl lt n' hn')
  have lo : 574 < p' := by omega
  have hi : p' < 2331 := by omega
  have px := Softmax.Export.physical_bar hp hX bar (by simp) lo hi
  have py := Softmax.Export.physical_bar hp hX hb2 (by simp) lo hi
  rw [cta] at py
  dsimp only at px py
  have mand : Softmax.Export.mandatory ((X.tr h).take ih) =
      Softmax.Export.mandatory ((X.tr t).take jb) := by
    have o : ((X.tr h).take ih).countP (Execution.isBarId 0) =
        ((X.tr t).take jb).countP (Execution.isBarId 0) := ord
    omega
  obtain ⟨i,a1,a2,a3⟩ := bar_round_facts hp hX hf bar hpc
  obtain ⟨i',b1,b2,b3⟩ := bar_round_facts hp hX hf hb2 hpc
  have ii : i' = i := by omega
  subst ii
  exact ⟨ih,c',hb2,ord,by omega,by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.ScratchSlot -/

section

public section

/-! # A scratch read returns the bytes of one scratch store of its warp and round

The four bytes a lane reads at pc 2252 are the bytes of the payload of one scratch store of pc
2250, issued by a lane of the warp the reading lane's index modulo four names, in the reader's
round: the stores that supply the bytes are in one warp's slot at one barrier ordinal, so they
write the same bytes (`stores_equal`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Shared Softmax.Export Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A scratch read returns the bytes of one scratch store**, of the warp and the round of the
reader. -/
theorem scratch_slot (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    {g j a bs} (read : X.get (g, j) = some ⟨2252, .rd a bs⟩) :
    ∃ h u dst ys, X.get (h, u) = some ⟨2250, .wr dst ys⟩ ∧ (∀ b < 4, bs[b]? = some ys[b]?) ∧
      h / L.block = g / L.block ∧ h % L.block / 32 % 4 = g % L.block % 4 ∧
      V5.pollRound 1257 ((X.tr h).take u) = V5.pollRound 1257 ((X.tr g).take j) := by
  have lg := data_site hp hX read (by simp) (by dsimp; decide) (by dsimp; decide)
  obtain ⟨u, rfl, sync⟩ := read_sync hp hX read
  have ord : barOrdinal X g (u + 1) = barOrdinal X g u + 1 := by
    unfold barOrdinal
    rw [List.take_add_one, show (X.tr g)[u]? = _ from sync, List.countP_append]
    rfl
  have uni := rescale_agree_by hp hX hf (fun m _ => agree m) sync (by simp) rfl rfl lg
  have pub := scratch_next_publication hp hX hf read
    (fun h' ch lh' n' lt' => uni h' g ch lh' rfl lg n' lt')
  obtain ⟨whereRead, size⟩ := scratch_read hp hX read
  have sample : ∀ b < 4, ∃ h u' dst ys,
      ScratchByte L X g (u + 1) b a bs (barOrdinal X g u) h u' dst ys :=
    fun b hb => scratch_sample hp hX read ord pub (by omega)
  have warp : ∀ {b h u' dst ys}, ScratchByte L X g (u + 1) b a bs (barOrdinal X g u) h u' dst ys →
      h % L.block / 32 % 4 = g % L.block % 4 := fun s => by
    obtain ⟨l1, -⟩ := scratch_store hp hX s.store
    have e := (l1.symm.trans s.addr).trans whereRead
    have := (Loc.mk.inj e).2.2
    have hb := hp.block
    simp only [hb] at this ⊢
    omega
  obtain ⟨h0, u0, d0, y0, s0⟩ := sample 0 (by omega)
  have peer := scratch_peer_round hp hX hf read s0.sync s0.cta s0.low s0.epoch
    (visits_equal hp hX sync s0.sync s0.cta s0.low s0.epoch
      (fun h' ch lh' n' lt' => uni h' g ch lh' rfl lg n' lt'))
  refine ⟨h0, u0, d0, y0, s0.store, fun b hb => ?_, s0.cta, warp s0, ?_⟩
  · obtain ⟨h1, u1, d1, y1, s1⟩ := sample b hb
    have hw : h1 % L.block / 32 = h0 % L.block / 32 := by
      have := warp s1
      have := warp s0
      have := s0.low
      have := s1.low
      have hb := hp.block
      simp only [hb] at *
      omega
    rw [s1.value, stores_equal hp hX hf equal (fun n _ => agree n) s1.store s0.store
      (s1.cta.trans s0.cta.symm) hw (by rw [← ord_store s1.store, ← ord_store s0.store,
        s1.epoch, s0.epoch])]
  · have a1 := poll_keep s0.store (by show 2250 ≠ 1257; omega)
    have a2 := poll_keep sync (by show 2251 ≠ 1257; omega)
    rw [← a1, peer.2, a2]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Mbar.ScalarLane -/

section

public section

/-! # Every data lane's polls of a commit slot reach lane zero's later publication

A data lane's poll of a score slot or of the output slot precedes its rendezvous at pc 1012 of the
round, which is counted by lane zero's rendezvous of the round directly before its publication. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.MbarRing MbarRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {c : Nat}

/-- **A data lane's poll of a score or done slot reaches the publication that follows lane
zero's rendezvous of the poll's round.** -/
theorem ToArrival.lane (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X) (hc : c<L.grid) {o : Object}
    (cm : (∃ s, o = Object.score s) ∨ o = Object.done) {t : Nat} (lt : t%L.block<128)
    (cta : t/L.block=c) : ToArrival L X c (o.loc L c) t := by
  intro j ka l tx cnt rel sc arr enough
  have hz : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : c*L.block/L.block=c := by simp [hp.block]
  have lp : c*L.block%L.block<128 := by simp [hp.block]
  have ct : t/L.block=c*L.block/L.block := by rw [cz,cta]
  have ht : t<L.threads := by
    simp only [Launch.threads,hp.block] at *
    omega
  obtain ⟨u,c0,hu,bar⟩ := Softmax.Export.arrive_source hp hX arr
  have len : ka<(X.tr (c*L.block)).length := (List.getElem?_eq_some_iff.mp arr).1
  obtain ⟨ib,c',hb,ord,pr1,pr2⟩ := Tmem.peer_bar hp hX hf safe (t := c*L.block) (h := t)
    (Or.inr (Or.inr (Or.inr rfl))) bar (by omega) lp lt ct
  obtain ⟨pn,ps⟩ := Softmax.Export.arrival_polls hp hX hf arr
  subst hu
  have k1 := Tmem.poll_keeps 1257 bar
  have k2 := Tmem.poll_keeps 2239 bar
  have same : roundAt X t ib o.pc = roundAt X (c*L.block) (u+1) o.pc := by
    rcases cm with ⟨s,rfl⟩|rfl <;> simp only [roundAt,Object.pc] <;> omega
  have n1 := Scalar.count rows ht o ib
  have n2 := Scalar.count rows hz o (u+1)
  rw [cta] at n1
  rw [cz] at n2
  rw [n2,← same,← n1] at enough
  have hl : ib<(X.tr t).length := (List.getElem?_eq_some_iff.mp hb).1
  have wt : t%L.block/32 ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
  have w0 : c*L.block%L.block/32 ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
  have witness : Witness L X (.thread (t,ib)) (c*L.block,u) :=
    NamedBar.D_same_ordinal_witness hX (Export.barZeroSources hp hX)
      (by simp [CtaBarrier.warps,hp.block]) (Finset.card_range _)
      (by simp [CtaBarrier.warps,hp.block]) (by simp [CtaBarrier.target])
      ⟨lt_of_get hX hb,lt_of_get hX bar,ct⟩ hb bar (by omega)
      wt w0 ord
  exact (Relation.TransGen.single (Reach.poll_guard (spin hX) hl enough)).tail
    (DepStep.of_witness L witness) |>.tail (DepStep.of_resumes L
      (Resumes.of_blocking (f := (c*L.block,u+1)) bar rfl ⟨rfl,Nat.lt_succ_self _,len⟩))

/-- **Every data lane's polls of the score slots and of the done slot reach the notifications of
the elected lane's later commits.** -/
theorem lane_reach (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) {t : Nat} (lt : t%L.block<128) (cta : t/L.block=c)
    {o : Object} (cm : (∃ s, o = Object.score s) ∨ o = Object.done) :
    Notify.Reach L kernel Assumptions.all X (o.loc L c) (KV.leader L X c 7) (o.loc L c) 0 t := by
  have ih := goals_all hp hX hf rows init words
  refine Reach.notify_reach hX (notification hp hX hf rows init (c := c) cm) fun n hn => ?_
  rcases cm with ⟨s,rfl⟩|rfl
  · intro x hx hn' j hj
    obtain ⟨⟨k,r,hk,hid,-,-⟩,pc,sp,getc,hm,ht,hcnt⟩ := Notify.Obj.S_rec
      (notification hp hX hf rows init (c := c) (.inl ⟨s,rfl⟩)) hx
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
    subst hn'
    exact score_path hp hX hf rows init words hc
      (ToArrival.lane hp hX hf safe rows hc (.inl ⟨s,rfl⟩) lt cta) getc hm mem (by omega)
      fun n' hn'' _ => ih c hc n' hn''
  · intro x hx hn' j hj
    obtain ⟨⟨k,r,hk,hid,-,-⟩,pc,sp,getc,hm,ht,hcnt⟩ := Notify.Obj.S_rec
      (notification hp hX hf rows init (c := c) (.inr rfl)) hx
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
    subst hn'
    exact done_path hp hX hf rows init words hc
      (ToArrival.lane hp hX hf safe rows hc (.inr rfl) lt cta) getc hm mem (by omega)
      fun n' hn'' _ => ih c hc n' hn''

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Tmem.Handoff -/

section

public section

/-! # A mandatory rendezvous between two events of data lanes orders them

Two Tensor Memory events of data lanes of one CTA, with the first before fewer mandatory
rendezvous than the second, are ordered: the second's last mandatory rendezvous has a peer of the
same ordinal in the first's lane, which the first precedes. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Protocol.Shared
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A mandatory rendezvous is counted by `mandatory`. -/
public theorem mandatory_step {es : List Event} {i : Nat} {e : Event} (get : es[i]? = some e)
    (pc : e.pc = 2241 ∨ e.pc = 2251 ∨ e.pc = 999 ∨ e.pc = 1012) :
    Softmax.Export.mandatory (es.take (i+1)) = Softmax.Export.mandatory (es.take i) + 1 := by
  unfold Softmax.Export.mandatory
  rw [List.take_add_one, get]
  rcases pc with h|h|h|h <;> simp [h] <;> omega

/-- A Tensor Core event is no mandatory rendezvous. -/
public theorem mandatory_tc (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    {t u pc k} (hx : X.get (t,u) = some ⟨pc,.tc k⟩) :
    Softmax.Export.mandatory ((X.tr t).take (u+1)) =
      Softmax.Export.mandatory ((X.tr t).take u) := by
  have isb := Lib.zero_event hX hb hx (fun f => nofun)
  have pcs : ¬(pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012) := by
    rintro (rfl|rfl|rfl|rfl) <;> simp [Execution.isBarId] at isb <;> revert isb <;> decide +kernel
  have : (X.tr t)[u]? = some ⟨pc,.tc k⟩ := hx
  unfold Softmax.Export.mandatory
  rw [List.take_add_one, this]
  have h1 : pc ≠ 2241 := fun h => pcs (.inl h)
  have h2 : pc ≠ 2251 := fun h => pcs (.inr (.inl h))
  have h3 : pc ≠ 999 := fun h => pcs (.inr (.inr (.inl h)))
  have h4 : pc ≠ 1012 := fun h => pcs (.inr (.inr (.inr h)))
  simp [List.countP_append, h1, h2, h3, h4]

/-- `mandatory` of a prefix grows with it. -/
public theorem mandatory_mono (es : List Event) {j k : Nat} (le : j ≤ k) :
    Softmax.Export.mandatory (es.take j) ≤ Softmax.Export.mandatory (es.take k) := by
  unfold Softmax.Export.mandatory
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (V5.Core.countP_take_mono _ es le)
    (V5.Core.countP_take_mono _ es le)) (V5.Core.countP_take_mono _ es le))
    (V5.Core.countP_take_mono _ es le)

/-- **A Tensor Memory event before fewer mandatory rendezvous than another data lane's event is
before it.** The first event is not the last of its lane. -/
public theorem mandatory_handoff (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) {t t' i j pc k}
    (hx : X.get (t,i) = some ⟨pc,.tc k⟩) (lt : t%L.block < 128) (lt' : t'%L.block < 128)
    (cta : t/L.block = t'/L.block) (hy : j < (X.tr t').length)
    (nu : ∀ u ev, u < j → X.get (t',u) = some ev → ∀ f, ev.kind ≠ .ub f)
    (hm : Softmax.Export.mandatory ((X.tr t).take i) <
      Softmax.Export.mandatory ((X.tr t').take j)) :
    i+1 < (X.tr t).length ∧ baseCausality L X (t,i) (t',j) ∧ NoUbBefore X t (i+2) := by
  obtain ⟨jb,pcb,cb,hjb,hbar,hpcb,hmand⟩ := last_bar hX hp.block (t := t') nu (by omega)
  obtain ⟨ib,c',hb,ord,pr1,pr2⟩ := peer_bar hp hX hf safe (t := t') (h := t) hpcb hbar
    (by omega) lt' lt cta
  obtain ⟨i1,a1,a2,a3⟩ := bar_round_facts hp hX hf hbar hpcb
  obtain ⟨i2,b1,b2,b3⟩ := bar_round_facts hp hX hf hb hpcb
  have same : Softmax.Export.mandatory ((X.tr t).take ib) =
      Softmax.Export.mandatory ((X.tr t').take jb) := by
    have : i2 = i1 := by omega
    omega
  have before : i < ib := by
    by_contra! le
    have ne : ib ≠ i := by
      rintro rfl
      rw [hb] at hx
      cases hx
    have step := mandatory_step (es := X.tr t) (i := ib) hb hpcb
    have mono := mandatory_mono (X.tr t) (show ib+1 ≤ i by omega)
    omega
  have hl : ib < (X.tr t).length := (List.getElem?_eq_some_iff.mp hb).1
  exact ⟨by omega,scratch_handoff hp hX hb hbar cta lt lt' ord before (by omega) hy,
    noUbUpto hX hb (fun _ => nofun) (by omega)⟩

/-- **A Tensor Core event before fewer mandatory rendezvous than lane zero's publication is before
it.** The first event is not the last of its lane. -/
public theorem arrival_handoff (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) {p ia l tx cnt rel sc t u pc k}
    (arr : X.get (p,ia) = some ⟨1013,.arrive l tx cnt rel sc⟩) (lp : p%L.block < 128)
    (lt : t%L.block < 128) (cta : t/L.block = p/L.block)
    (hx : X.get (t,u) = some ⟨pc,.tc k⟩)
    (low : Softmax.Export.mandatory ((X.tr t).take u) <
      4*(((X.tr p).take ia).countP (fun e : Event => e.pc == 1013)) + 2) :
    u+1 < (X.tr t).length ∧ baseCausality L X (t,u) (p,ia) ∧ NoUbBefore X t (u+2) := by
  obtain ⟨u0,c,hu0,bar⟩ := Softmax.Export.arrive_source hp hX arr
  obtain ⟨pn,-⟩ := Softmax.Export.arrival_polls hp hX hf arr
  obtain ⟨i,-,b2,b3⟩ := bar_round_facts hp hX hf bar (Or.inr (Or.inr (Or.inr rfl)))
  subst hu0
  rw [poll_keeps 2239 bar] at pn
  have step := mandatory_step (es := X.tr p) (i := u0) bar (Or.inr (Or.inr (Or.inr rfl)))
  apply mandatory_handoff hp hX hf safe hx lt lp cta (List.getElem?_eq_some_iff.mp arr).1
    (fun v ev hv get => Frame5.noUbBefore_of_get hX arr v hv ev get)
  simp [barPos] at b3
  dsimp only
  omega

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.ScratchWord -/

section

public section

/-! # The four bytes of a scratch word come from one store

The four bytes a lane reads at pc 2252 are the bytes of the payload of one scratch store of pc
2250: the stores that supply the bytes are in one warp's slot at one barrier ordinal, so they write
the same bytes (`stores_equal`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Shared Softmax.Export Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A scratch read rebuilds to the minimum of the last stage's words** of a lane of the warp the
reading lane's index modulo four names, in the reader's round, when the words of the butterfly's
stages are data. -/
theorem scratch_min (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    {g j a bs} (read : X.get (g, j) = some ⟨2252, .rd a bs⟩) :
    ∃ v h j' a' r', rebuild 3 bs = .ok v ∧ Ref.Epilogue.D32 v ∧ v = Lib.minWord a' r' ∧
      Stage X 3 h j' a' r' ∧ h / L.block = g / L.block ∧ h % L.block / 32 % 4 = g % L.block % 4 ∧
      V5.pollRound 1257 ((X.tr h).take (j' + 1)) = V5.pollRound 1257 ((X.tr g).take j) := by
  obtain ⟨h, u, dst, ys, store, byte, cta, warp, round⟩ := scratch_slot hp hX hf agree equal read
  obtain ⟨j', a', r', rfl, st, hys⟩ := store_back hp hX store
  have lane := data_site hp hX store (by simp) (by dsimp; decide) (by dsimp; decide)
  obtain ⟨da, dr⟩ := stage_dat hp hX hf hR 3 (by omega) h j' a' r' lane st
  let v := Lib.minWord a' r'
  obtain ⟨hdv, hRebuild⟩ : Ref.Epilogue.D32 v ∧ rebuild 3 (v.toBytes.map some) = .ok v :=
    Lib.minWord_rebuild da dr
  have hst : storedBytes v = v.toBytes := by
    unfold storedBytes
    rw [storeValue_of_bytes (by simpa using hdv.2.1)]
    rfl
  obtain ⟨-, size⟩ := scratch_read hp hX read
  have len := (hX.rf _ _ _ (show X.MemReads (.thread (g, j)) a bs from .inl ⟨_, read⟩)).1
  have hbs : bs = v.toBytes.map some := by
    apply List.ext_getElem?
    intro b
    by_cases hb : b < 4
    · have hl : v.toBytes.length = 4 := by simp [Value.toBytes, hdv.2.1]
      change ys = storedBytes v at hys
      rw [byte b hb, hys, hst, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : b < v.toBytes.length)]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
      simp [Value.toBytes, hdv.2.1]
      omega
  exact ⟨v, h, j', a', r', hbs ▸ hRebuild, hdv, rfl, st, cta, warp, round⟩

/-- **A scratch read rebuilds to a datum**, when the words of the butterfly's stages are data. -/
theorem scratch_rebuild (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    {g j a bs} (read : X.get (g, j) = some ⟨2252, .rd a bs⟩) :
    ∃ v, rebuild 3 bs = .ok v ∧ Ref.Epilogue.D32 v := by
  obtain ⟨v, -, -, -, -, hv, hd, -⟩ := scratch_min hp hX hf agree equal hR read
  exact ⟨v, hv, hd⟩

/-- **A scratch read returns a datum.** -/
theorem scratch_dat (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    {g j a bs} (read : X.get (g, j) = some ⟨2252, .rd a bs⟩) :
    Ref.Epilogue.D32 (Lib.loadWord bs) := by
  obtain ⟨v, hv, hd⟩ := scratch_rebuild hp hX hf agree equal hR read
  unfold Lib.loadWord
  rw [hv]
  exact hd

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Tmem.MmaDone -/

section

public section

/-! # An MMA is done before what follows lane zero's poll of a commit slot

The elected MMA lane's commit to a score slot or to the output slot is observed by lane zero's poll
with as many earlier polls as the commit has earlier commits (`Notify.Obj.observes`). An MMA with at
most that many earlier commits to the slot is before the commit, so it is done before every event
that follows the poll. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow PTX.TcMma
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem poll_scope {c g k pc p ok acq sc o}
    (rows : MbarRows Q L X) (hg : g < L.threads) (cm : (∃ s, o = Object.score s) ∨ o = Object.done)
    (get : X.get (g,k) = some ⟨pc,.wait (o.loc L c) p ok acq sc⟩) : acq = true ∧ sc = .cta := by
  obtain ⟨-,use⟩ := uses rows hg get rfl
  cases use with
  | init kd => cases kd
  | scoreWait _ _ w | doneWait _ _ w | probWait _ _ w =>
    obtain ⟨ok',kd⟩ := w
    obtain ⟨-,-,-,h1,h2⟩ := Kind.wait.inj kd
    exact ⟨h1,h2⟩
  | scoreCommit _ _ bad | doneCommit _ _ bad =>
    obtain ⟨_,kd,_⟩ := bad
    cases kd
  | probArrive _ _ bad => cases bad

/-- **An MMA with at most `u` earlier commits to the slot is done before every event that follows
lane zero's poll with `u` earlier polls of the slot.** -/
public theorem mma_done_reach (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    {c : Nat} (hc : c < L.grid) {o : Object} (cm : (∃ s, o = Object.score s) ∨ o = Object.done)
    {h : Nat} (hh : h < L.threads) (cta : h/L.block = c)
    (R : Notify.Reach L kernel Assumptions.all X (o.loc L c) (KV.leader L X c 7) (o.loc L c) 0 h)
    {j u pc p acq sc}
    (get : X.get (h,j) = some ⟨pc,.wait (o.loc L c) p true acq sc⟩)
    (hq : V5.okPolls (o.loc L c) ((X.tr h).take j) = u) {x : EvId} {pc0 dd s acc mask}
    (hx : X.get x = some ⟨pc0,.tc (.mma dd s acc mask)⟩) (hxc : x.1 = KV.leader L X c 7)
    (few : ((X.tr x.1).take x.2).countP (commitsTo (o.loc L c)) ≤ u) {e : EvId}
    (po : baseCausality L X (h,j) e) : DoneBefore L X x e := by
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  obtain ⟨hacq,hsc⟩ := poll_scope (c := c) rows hh cm get
  subst hacq hsc
  have O := notification hp hX hf rows init (c := c) cm
  obtain ⟨ic,pc',sp,rank,hget,hm,ht,hcnt,hrk,hobs⟩ := O.observes hX R get (by simpa using hq)
  obtain ⟨g,k⟩ := x
  simp only at hxc
  subst hxc
  have hk : k < ic := by
    by_contra! le
    have step := countP_take_succ (p := commitsTo (o.loc L c)) hget (by simp [commitsTo,hm])
    have ne : ic ≠ k := by
      rintro rfl
      rw [hget] at hx
      cases hx
    have mono := countP_take_mono (commitsTo (o.loc L c)) (X.tr (KV.leader L X c 7))
      (show ic+1 ≤ k by omega)
    simp only at few
    omega
  refine .inl ⟨(h,j),.cta,⟨_,_,⟨(KV.leader L X c 7,ic),sp,rank,rfl,
    ⟨rfl,hk,.inl ⟨dd,s,acc,mask,pc0,hx⟩,sp,pc',hget⟩,⟨pc',hget⟩,ht,hrk⟩,hobs⟩,?_,po⟩
  show ScopesMeet L .cluster (KV.leader L X c 7) .cta h
  exact ⟨⟨hy,hh,by rw [cy,cta]⟩,hh,hy,by rw [cy,cta]⟩

/-- **The same for lane zero's own poll.** -/
public theorem mma_done_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) {c : Nat} (hc : c < L.grid) {o : Object}
    (cm : (∃ s, o = Object.score s) ∨ o = Object.done) {j u pc p acq sc}
    (get : X.get (c*L.block,j) = some ⟨pc,.wait (o.loc L c) p true acq sc⟩)
    (hq : V5.okPolls (o.loc L c) ((X.tr (c*L.block)).take j) = u) {x : EvId} {pc0 dd s acc mask}
    (hx : X.get x = some ⟨pc0,.tc (.mma dd s acc mask)⟩) (hxc : x.1 = KV.leader L X c 7)
    (few : ((X.tr x.1).take x.2).countP (commitsTo (o.loc L c)) ≤ u) {e : EvId}
    (po : baseCausality L X (c*L.block,j) e) : DoneBefore L X x e := by
  have hz : c*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  refine mma_done_reach hp hX hf rows init hc cm hz (by simp [hp.block])
    (Reach.notify_reach hX (notification hp hX hf rows init (c := c) cm) fun n hn => ?_)
    get hq hx hxc few po
  rcases cm with ⟨s,rfl⟩|rfl
  · exact (goals_all hp hX hf rows init words c hc n hn).2.1 s
  · exact (goals_all hp hX hf rows init words c hc n hn).2.2

/-- **The same for a data lane's poll.** -/
public theorem mma_done_lane (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) {c : Nat} (hc : c < L.grid) {o : Object}
    (cm : (∃ s, o = Object.score s) ∨ o = Object.done) {t : Nat} (lt : t%L.block < 128)
    (cta : t/L.block = c) {j u pc p acq sc}
    (get : X.get (t,j) = some ⟨pc,.wait (o.loc L c) p true acq sc⟩)
    (hq : V5.okPolls (o.loc L c) ((X.tr t).take j) = u) {x : EvId} {pc0 dd s acc mask}
    (hx : X.get x = some ⟨pc0,.tc (.mma dd s acc mask)⟩) (hxc : x.1 = KV.leader L X c 7)
    (few : ((X.tr x.1).take x.2).countP (commitsTo (o.loc L c)) ≤ u) {e : EvId}
    (po : baseCausality L X (t,j) e) : DoneBefore L X x e :=
  mma_done_reach hp hX hf rows init hc cm (V5.Frame.lt_of_get hX get) cta
    (lane_reach hp hX hf safe rows init words hc lt cta cm) get hq hx hxc few po

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Tmem.StoreArrival -/

section

public section

/-! # A softmax store is done before lane zero's publication of its round or a later one

The store's `wait::st` is before the thread's rendezvous at pc 1012 of the round of the
publication (its own round is not later), which has the ordinal of lane zero's rendezvous before the
publication: so the wait is before the publication (`arrival_handoff`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A store's `wait::st` is before lane zero's publication of its round or a later one.** -/
public theorem store_arrival (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {p ia l tx cnt rel sc t sk pcy a vals sh}
    (arr : X.get (p,ia) = some ⟨1013,.arrive l tx cnt rel sc⟩) (lp : p%L.block < 128)
    (lt : t%L.block < 128) (cta : t/L.block = p/L.block)
    (hy : X.get (t,sk) = some ⟨pcy,.tc (.st a vals sh)⟩) (hpcy : pcy = 1009 ∨ pcy = 2328)
    {r} (rd : V5.pollRound 1257 ((X.tr t).take sk) = r+1)
    (hr : r ≤ ((X.tr p).take ia).countP (fun e : Event => e.pc == 1013)) :
    (∃ pcw, X.get (t,sk+1) = some ⟨pcw,.tc .waitSt⟩) ∧ baseCausality L X (t,sk+1) (p,ia) := by
  have tc : isTcColl ⟨pcy,.tc (.st a vals sh)⟩ = true := by
    rcases hpcy with rfl|rfl <;> rfl
  obtain ⟨i,w,s1,-,s3,-⟩ := Export.st_round hp hX hf base hy tc hpcy
  have low : Softmax.Export.mandatory ((X.tr t).take sk) <
      4*(((X.tr p).take ia).countP (fun e : Event => e.pc == 1013)) + 2 := by
    rcases hpcy with rfl|rfl <;> simp at s3 <;> omega
  obtain ⟨len,-,nu⟩ := arrival_handoff hp hX hf safe arr lp lt cta hy low
  obtain ⟨e1,g1⟩ : ∃ e1, X.get (t,sk+1) = some e1 :=
    ⟨_,List.getElem?_eq_some_iff.mpr ⟨len,rfl⟩⟩
  obtain ⟨pcw,rfl⟩ := Export.st_wait hp hX hf nu hpcy hy g1
  refine ⟨⟨pcw,g1⟩,(arrival_handoff hp hX hf safe arr lp lt cta g1 ?_).2.1⟩
  rw [mandatory_tc hX hp.block hy]
  exact low

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.PstDone -/

section

public section

/-! # An MMA of the lane is done before a probability store of the round whose score it precedes

An MMA with at most `r / 2` earlier commits to the score slot of parity `r % 2` is before the
commit lane zero's poll of round `r` observes. The store of round `r` follows the round's last
mandatory rendezvous (pc 999) directly, and lane zero's poll precedes its own rendezvous of the
round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An MMA with at most `r / 2` earlier commits to the score slot is done before the round-`r`
probability store.** -/
public theorem mma_before_pst (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    {g k pc dst s acc mask t sk a vals sh r}
    (hx : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (hy : X.get (t,sk) = some ⟨1009,.tc (.st a vals sh)⟩) (lt : t%L.block < 128)
    (cta : g/L.block = t/L.block) (rd : V5.pollRound 1257 ((X.tr t).take sk) = r+1)
    (s3 : Softmax.Export.mandatory ((X.tr t).take sk) + 2 = 4*r+3)
    (few : ((X.tr g).take k).countP
      (commitsTo ((Object.score (MbarRow.slot2 r)).loc L (g/L.block))) ≤ r/2) :
    DoneBefore L X (g,k) (t,sk) := by
  obtain ⟨lead,-⟩ := mma_leader hp hX hf hx
  have hg := V5.Frame.lt_of_get hX hx
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have hz : g/L.block*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : g/L.block*L.block/L.block = g/L.block := by simp [hp.block]
  have lp : g/L.block*L.block%L.block < 128 := by rw [Nat.mul_mod_left]; omega
  have lent : sk < (X.tr t).length := (List.getElem?_eq_some_iff.mp hy).1
  have nu : ∀ i ev, i < sk → X.get (t,i) = some ev → ∀ f, ev.kind ≠ .ub f :=
    fun i ev hi get => Frame5.noUbBefore_of_get hX hy i hi ev get
  obtain ⟨jb,pcb,cb,hjb,hbar,hpcb,hmand⟩ := last_bar hX hp.block (t := t) nu (by omega)
  obtain ⟨ir,r1,r2,r3⟩ := bar_round_facts hp hX hf hbar hpcb
  have bp : barPos pcb ≤ 3 := by unfold barPos; split_ifs <;> omega
  have ir_r : ir = r := by omega
  subst ir_r
  obtain ⟨ib,cb',hb2,ord,p1,p2⟩ := peer_bar hp hX hf safe (t := t) (h := g/L.block*L.block)
    hpcb hbar (by omega) lt lp (by rw [cz,cta])
  have cnt := Protocol.Scalar.count rows hz (Object.score (MbarRow.slot2 ir)) ib
  change V5.okPolls ((Object.score (MbarRow.slot2 ir)).loc L (g/L.block*L.block/L.block))
    ((X.tr (g/L.block*L.block)).take ib) = (Object.score (MbarRow.slot2 ir)).visits
    (V5.pollRound 1257 ((X.tr (g/L.block*L.block)).take ib)) at cnt
  rw [cz,p1,r1] at cnt
  have vis : (Object.score (MbarRow.slot2 ir)).visits (ir+1) = (ir+1+2-1-ir%2)/2 := rfl
  obtain ⟨j,pcj,pj,acq,scj,hjib,hw,hq⟩ := MbarRing.UnitHandoff.exists_poll
    (m := (Object.score (MbarRow.slot2 ir)).loc L (g/L.block)) (h := g/L.block*L.block)
    (f := ib) (c := ir/2) (by rw [cnt,vis]; omega)
  have po : baseCausality L X (g/L.block*L.block,j) (t,sk) :=
    Protocol.Shared.scratch_handoff hp hX hb2 hbar (by rw [cz,cta]) lp lt ord hjib hjb lent
  exact mma_done_before hp hX hf rows init words hc (o := Object.score (MbarRow.slot2 ir))
    (Or.inl ⟨_,rfl⟩) hw hq hx lead.symm few po

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.QkPv -/

section

public section

/-! # A QK MMA of a buffer is done before the PV MMA that reads the probabilities of its block

The PV MMA of block `m` (state `b = m + 1`) follows `m / 2 + 1` polls of the probability slot of
its parity; the poll with `m / 2` earlier ones observes lane zero's publication of round `n ≥ m` of
that parity, which follows lane zero's score poll with `m / 2` earlier polls. A QK MMA of the
slot's parity and a block at most `m` has at most `m / 2` earlier commits to the slot, so lane
zero's poll observes a commit after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A QK MMA with at most `m / 2` earlier commits to the score slot is done before the PV MMA
whose probability slot of parity `m % 2` has `m / 2 + 1` polls before it.** -/
public theorem qk_before_pv (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) {g kq kp pcq dq sq aq mq pcp dp sp ap mp b}
    (hq : X.get (g,kq) = some ⟨pcq,.tc (.mma dq sq aq mq)⟩)
    (hv : X.get (g,kp) = some ⟨pcp,.tc (.mma dp sp ap mp)⟩)
    (pb : V5.pollRound 2510 ((X.tr g).take kp) = b) (one : 1 ≤ b)
    (few : ((X.tr g).take kq).countP
      (commitsTo ((Object.score (MbarRow.slot2 (b-1))).loc L (g/L.block))) ≤ (b-1)/2) :
    DoneBefore L X (g,kq) (g,kp) := by
  obtain ⟨lead,warp⟩ := mma_leader hp hX hf hv
  simp only at lead warp
  have hg := V5.Frame.lt_of_get hX hv
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have hz : g/L.block*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : g/L.block*L.block/L.block = g/L.block := by simp [hp.block]
  have hk : kp < (X.tr g).length := (List.getElem?_eq_some_iff.mp hv).1
  have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 (b-1))) kp
  change V5.okPolls ((Object.prob (MbarRow.slot2 (b-1))).loc L (g/L.block)) ((X.tr g).take kp) =
    (Object.prob (MbarRow.slot2 (b-1))).visits (V5.pollRound 2510 ((X.tr g).take kp)) at cnt
  rw [pb] at cnt
  have vis : (Object.prob (MbarRow.slot2 (b-1))).visits b = (b+2-1-(b-1)%2)/2 := rfl
  have hU := prob_handoff hp hX hf rows init words hc (MbarRow.slot2 (b-1))
  obtain ⟨j,pc,p,acq,sc,hjk,hw,hqq⟩ := UnitHandoff.exists_poll (m := (Object.prob
    (MbarRow.slot2 (b-1))).loc L (g/L.block)) (h := g) (f := kp) (c := (b-1)/2)
    (by rw [cnt,vis]; omega)
  obtain ⟨ia,harr,hsync⟩ := hU _ j pc p acq sc ((b-1)/2) lead.symm hw (by simpa using hqq)
    (g/L.block*L.block) ⟨0,rfl⟩
  obtain ⟨ev,hev,hit⟩ := hsync.arrives
  obtain ⟨tx,n,rel,sc',rfl,-⟩ := arrival_event rows hz hev hit
  obtain ⟨-,slot,bound⟩ := arrival_ordinal rows hz hev
  have hn : b-1 ≤ ((X.tr (g/L.block*L.block)).take ia).countP (fun e : Event => e.pc == 1013) := by
    have : (MbarRow.slot2 (b-1)).val = (b-1)%2 := rfl
    omega
  obtain ⟨-,pn⟩ := Softmax.Export.arrival_polls hp hX hf hev
  have cnt2 := Protocol.Scalar.count rows hz (Object.score (MbarRow.slot2 (b-1))) ia
  change V5.okPolls ((Object.score (MbarRow.slot2 (b-1))).loc L (g/L.block*L.block/L.block))
    ((X.tr (g/L.block*L.block)).take ia) = (Object.score (MbarRow.slot2 (b-1))).visits
    (V5.pollRound 1257 ((X.tr (g/L.block*L.block)).take ia)) at cnt2
  rw [cz,pn] at cnt2
  have vis2 : ∀ n, (Object.score (MbarRow.slot2 (b-1))).visits n = (n+2-1-(b-1)%2)/2 :=
    fun _ => rfl
  obtain ⟨j2,pc2,p2,acq2,sc2,hj2,hw2,hq2⟩ := UnitHandoff.exists_poll
    (m := (Object.score (MbarRow.slot2 (b-1))).loc L (g/L.block)) (h := g/L.block*L.block)
    (f := ia) (c := (b-1)/2) (by rw [cnt2,vis2]; omega)
  have len : ia < (X.tr (g/L.block*L.block)).length := (List.getElem?_eq_some_iff.mp hev).1
  have bc1 : baseCausality L X (g/L.block*L.block,j2) (g/L.block*L.block,ia) :=
    .single (.inl (po_of_source_not_access rfl hj2 len (by rw [hw2]; rfl)))
  have bc2 := hU.hb (h := g) (g := g/L.block*L.block) (e := ia) lead.symm hw
    (by simpa using hqq) ⟨0,rfl⟩ (by omega) hjk hk
  exact mma_done_before hp hX hf rows init words hc (o := Object.score (MbarRow.slot2 (b-1)))
    (Or.inl ⟨_,rfl⟩) hw2 hq2 hq lead.symm (by dsimp only; omega) (bc1.trans bc2)

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.StoreMma -/

section

public section

/-! # A softmax load or store is done before the MMA lane's event after its poll of the publication

The MMA lane's poll of the probability slot with `r / 2` earlier polls observes lane zero's
`r / 2`-th arrival on the slot, which is the publication of round `r` or of a later round of the
slot's parity; the `wait::st` of a store and the `wait::ld` of a load of that round are before every
such publication. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The publication of round `r` or a later one precedes the MMA lane's events after
`r / 2 + 1` polls of the probability slot of its parity.** -/
public theorem arrival_to_mma (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) {c : Nat} (hc : c < L.grid) {r k : Nat}
    (hk : k < (X.tr (Protocol.KV.leader L X c 7)).length)
    (polls : r/2+1 ≤ V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L c)
      ((X.tr (Protocol.KV.leader L X c 7)).take k)) :
    ∃ ia l tx cnt rel sc, X.get (c*L.block,ia) = some ⟨1013,.arrive l tx cnt rel sc⟩ ∧
      r ≤ ((X.tr (c*L.block)).take ia).countP (fun e : Event => e.pc == 1013) ∧
      baseCausality L X (c*L.block,ia) (Protocol.KV.leader L X c 7,k) := by
  have hz : c*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have hU := prob_handoff hp hX hf rows init words hc (MbarRow.slot2 r)
  obtain ⟨j,pc,p,acq,sc,hjk,hw,hq⟩ := UnitHandoff.exists_poll polls
  obtain ⟨ia,harr,hsync⟩ := hU _ j pc p acq sc (r/2) rfl hw (by simpa using hq) (c*L.block)
    ⟨0,rfl⟩
  obtain ⟨ev,hev,hit⟩ := hsync.arrives
  obtain ⟨tx,n,rel,sc',rfl,-⟩ := arrival_event rows hz hev hit
  obtain ⟨-,slot,bound⟩ := arrival_ordinal rows hz hev
  have : (MbarRow.slot2 r).val = r%2 := rfl
  exact ⟨ia,_,tx,n,rel,sc',hev,by omega,hU.hb (h := Protocol.KV.leader L X c 7) (g := c*L.block)
    (e := ia) rfl hw (by simpa using hq) ⟨0,rfl⟩ (by omega) hjk hk⟩

/-- **A store of round `r` is done before the MMA lane's events after `r / 2 + 1` polls of the
probability slot of its parity.** -/
public theorem store_before_mma (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X) {c : Nat}
    (hc : c < L.grid) {t sk pcy a vals sh r}
    (hy : X.get (t,sk) = some ⟨pcy,.tc (.st a vals sh)⟩) (hpcy : pcy = 1009 ∨ pcy = 2328)
    (lt : t%L.block < 128) (cta : t/L.block = c)
    (rd : V5.pollRound 1257 ((X.tr t).take sk) = r+1) {k : Nat}
    (hk : k < (X.tr (Protocol.KV.leader L X c 7)).length)
    (polls : r/2+1 ≤ V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L c)
      ((X.tr (Protocol.KV.leader L X c 7)).take k)) :
    StoreDoneBefore L X (t,sk) (Protocol.KV.leader L X c 7,k) := by
  have lp : c*L.block%L.block < 128 := by rw [Nat.mul_mod_left]; omega
  have cz : c*L.block/L.block = c := by simp [hp.block]
  obtain ⟨ia,l,tx,n,rel,sc,hev,hr,bc2⟩ := arrival_to_mma hp hX hf rows init words hc hk polls
  obtain ⟨⟨pcw,g1⟩,bc⟩ := store_arrival hp hX hf safe base hev lp lt (by rw [cta,cz]) hy hpcy
    rd hr
  exact ⟨⟨a,vals,sh,pcy,hy⟩,.inl ⟨(t,sk+1),⟨pcw,g1⟩,rfl,Nat.lt_succ_self _,.inl (bc.trans bc2)⟩⟩

/-- **A load of round `r` is waited for before the MMA lane's events after `r / 2 + 1` polls of
the probability slot of its parity.** -/
public theorem ld_before_mma (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X) {c : Nat}
    (hc : c < L.grid) {t k0 pcy a vals sh r}
    (hy : X.get (t,k0) = some ⟨pcy,.tc (.ld a vals sh)⟩) (hpcy : pcy = 1265 ∨ pcy = 2260)
    (lt : t%L.block < 128) (cta : t/L.block = c)
    (rd : V5.pollRound 1257 ((X.tr t).take k0) = r+1) {k : Nat}
    (hk : k < (X.tr (Protocol.KV.leader L X c 7)).length)
    (polls : r/2+1 ≤ V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L c)
      ((X.tr (Protocol.KV.leader L X c 7)).take k)) :
    WaitBefore L X .waitLd (t,k0) (Protocol.KV.leader L X c 7,k) := by
  have lp : c*L.block%L.block < 128 := by rw [Nat.mul_mod_left]; omega
  have cz : c*L.block/L.block = c := by simp [hp.block]
  obtain ⟨ia,l,tx,n,rel,sc,hev,hr,bc2⟩ := arrival_to_mma hp hX hf rows init words hc hk polls
  have tc : isTcColl ⟨pcy,.tc (.ld a vals sh)⟩ = true := by
    rcases hpcy with rfl|rfl <;> rfl
  obtain ⟨i,w,s1,-,s3,-,-⟩ := Export.ld_round hp hX hf base hy tc hpcy
  have low : Softmax.Export.mandatory ((X.tr t).take k0) <
      4*(((X.tr (c*L.block)).take ia).countP (fun e : Event => e.pc == 1013)) + 2 := by
    rcases hpcy with rfl|rfl
    · by_cases h0 : i = 0 <;> simp [h0] at s3 <;> omega
    · simp at s3
      omega
  obtain ⟨len,-,nu⟩ := arrival_handoff hp hX hf safe hev lp lt (by rw [cta,cz]) hy low
  obtain ⟨e1,g1⟩ : ∃ e1, X.get (t,k0+1) = some e1 :=
    ⟨_,List.getElem?_eq_some_iff.mpr ⟨len,rfl⟩⟩
  obtain ⟨pcw,rfl⟩ := Export.ld_wait hp hX hf nu (by omega) hy g1
  refine ⟨(t,k0+1),⟨pcw,g1⟩,rfl,Nat.lt_succ_self _,.inl ((arrival_handoff hp hX hf safe hev lp lt
    (by rw [cta,cz]) g1 ?_).2.1.trans bc2)⟩
  rw [mandatory_tc hX hp.block hy]
  exact low

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.LdOrderO -/

section

public section

/-! # An accumulator load is ordered with every writer of its cells

The load of round `r` (pc 2260) and the epilogue's load (pc 2607) read the 128 accumulator columns,
64 registers per lane, as the rescale store of the same lane writes them: a cell fixes the thread,
so the loads and the stores are in program order. The PV MMAs of blocks at most `r` are done
before the load of round `r` by its polls of the done slot; the later ones follow the load's wait
through lane zero's publication. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The cell of an accumulator load's register** (the load of a round or the epilogue's). -/
public theorem ld_o_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k0 pc a vals sh j}
    (he : X.get (t,k0) = some ⟨pc,.tc (.ld a vals sh)⟩) (hpc : pc = 2260 ∨ pc = 2607)
    (hj : j < vals.length) :
    ∃ kk, kk < 4 ∧ a = 256 + kk*2^21 ∧ sh = .s16x32bx2 64 ∧ j < 64 ∧ t%L.block < 128 ∧
      tcDataCell L t sh a j = ⟨t/L.block, t%L.block/32%4*32 + laneOf L t % 16,
        256 + (if laneOf L t < 16 then 0 else 64) + j⟩ := by
  have lt := Export.tc_data_lane hp hX hf he (by rcases hpc with rfl|rfl <;> rfl)
  obtain ⟨i,kk,hk4,hpa,hsh,hlen⟩ := ld_static hp hX hf base he
  obtain ⟨-,ha⟩ : (pc = 2260 ∨ pc = 2607) ∧ a = 256 + kk*2^21 := by
    rcases hpa with ⟨rfl,h⟩ | h
    · omega
    · exact h
  subst ha hsh
  exact ⟨kk,hk4,rfl,rfl,by omega,lt,cell_split L t 256 64 kk j (by omega)⟩

/-- **An accumulator load and a store writing one of its cells are in program order.** -/
public theorem ld_o_store (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k0 pc a vals sh j w}
    (he : X.get (t,k0) = some ⟨pc,.tc (.ld a vals sh)⟩) (hpc : pc = 2260 ∨ pc = 2607)
    (hj : j < vals.length) (hs : StoreCell L X w (tcDataCell L t sh a j)) :
    WriteBefore L X w (t,k0) ∨ ReadBefore L X .ld (t,k0) w := by
  have ht := V5.Frame.lt_of_get hX he
  obtain ⟨kk,hk4,rfl,rfl,hj64,lt,-⟩ := ld_o_cell hp hX hf base he hpc hj
  obtain ⟨gq,kq⟩ := w
  obtain ⟨lt',tt',kw⟩ := st_write_cell hp hX hf base hs
  dsimp only at lt' tt'
  rcases kw with ⟨a',vals',ba,wd',jj,hy,ha',hb,hj',hc'⟩ | ⟨a',vals',wd',jj,hy,ha',hj',hc'⟩
  · exfalso
    obtain ⟨-,c1,-⟩ := p_cols (L := L) (g := gq) (w := wd') hb hj'
    rw [ha'] at hc'
    rw [← hc'] at c1
    rw [cell_split L t 256 64 kk j (by omega)] at c1
    dsimp only at c1
    split_ifs at c1 <;> omega
  rw [ha'] at hc'
  have c1 := congrArg Cell.cta hc'
  rw [cell_split L t 256 64 kk j (by omega),cell_split L gq 256 64 wd' jj (by omega)] at c1
  dsimp only at c1
  have same : t = gq := split_thread (L := L) (off := 64) (ba := 256) (by omega) (by omega)
    (by omega) lt lt' c1 hc'
  subst same
  have lenk : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  have lenq : kq < (X.tr t).length := (List.getElem?_eq_some_iff.mp hy).1
  have ne : kq ≠ k0 := by
    rintro rfl
    rw [hy] at he
    simp only [Option.some.injEq, Event.mk.injEq] at he
    obtain ⟨rfl,-⟩ := he
    omega
  rcases Nat.lt_or_gt_of_ne ne with early | late
  · exact .inl (.inr (.inl ⟨⟨_,_,_,_,hy⟩,.inr (.inl ⟨TcMma.sameWarp_self ht,
      .inl (baseCausality_of_tc_po hy rfl early lenk),⟨_,_,_,_,hy⟩,⟨_,_,_,_,he⟩⟩)⟩))
  · exact .inr (.inr ⟨TcMma.sameWarp_self ht,.inl (baseCausality_of_tc_po he rfl late lenq),
      ⟨_,_,_,_,he⟩,⟨_,_,_,_,hy⟩⟩)

/-- **An accumulator load of round `r` and a PV MMA writing one of its cells are ordered.** -/
public theorem ld_o_pv (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh j w}
    (he : X.get (t,k0) = some ⟨2260,.tc (.ld a vals sh)⟩) (hj : j < vals.length)
    (hm : X.MmaCell w (tcDataCell L t sh a j)) :
    WriteBefore L X w (t,k0) ∨ ReadBefore L X .ld (t,k0) w := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have tc : isTcColl ⟨2260,.tc (.ld a vals sh)⟩ = true := rfl
  obtain ⟨r,wd,s1,s2,-,-,pos⟩ := Export.ld_round hp hX hf base he tc (.inr rfl)
  obtain ⟨kk,hk4,rfl,rfl,hj64,lt,cellEq⟩ := ld_o_cell hp hX hf base he (.inl rfl) hj
  simp at s2
  rw [cellEq] at hm
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  obtain ⟨pcw,d,s,acc,mask,gw,cw,l1,h1,-,-,kw⟩ := mma_write_cell hp hX hf base hm
  obtain ⟨gq,kq⟩ := w
  dsimp only at cw l1 h1
  rcases kw with ⟨jq,-,hd,-⟩ | ⟨jp,hpq,hd,-⟩
  · exfalso
    split_ifs at l1 h1 <;> omega
  obtain ⟨b,-,pb,one,-,-,warp,-⟩ := Mma.Export.pv_block hp hX hf base gw ⟨jp,hpq⟩
  have pv : pcw ∈ [2530,2533,2535,2537,2539,2541,2543,2545] := by
    obtain rfl := hpq
    fin_cases jp <;> decide
  obtain ⟨lead,-⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t/L.block) 7 = gq := by rw [cw]; exact lead
  have hg := V5.Frame.lt_of_get hX gw
  rcases Nat.lt_or_ge r b with big | small
  · refine .inr (.inl ?_)
    have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) kq
    change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (gq/L.block)) ((X.tr gq).take kq) =
      (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr gq).take kq)) at cnt
    rw [pb,← cw] at cnt
    have vis : (Object.prob (MbarRow.slot2 r)).visits b = (b+2-1-r%2)/2 := rfl
    have hk : kq < (X.tr gq).length := (List.getElem?_eq_some_iff.mp gw).1
    have := ld_before_mma hp hX hf safe base rows init words hc he (.inr rfl) lt rfl s1
      (k := kq) (by rw [lead2]; exact hk) (by rw [lead2,cnt,vis]; omega)
    rw [lead2] at this
    exact this
  · refine .inl (.inl (.inl ?_))
    have lpos := Protocol.Scalar.count rows ht Object.done k0
    change V5.okPolls (Object.done.loc L (t/L.block)) ((X.tr t).take k0) =
      Object.done.visits (V5.pollRound 2239 ((X.tr t).take k0)) at lpos
    rw [s2] at lpos
    have vis : Object.done.visits r = (r+1-1-0)/1 := rfl
    obtain ⟨jp',pcj,pj,acq,scj,hjk,hwj,hq⟩ := UnitHandoff.exists_poll
      (m := Object.done.loc L (t/L.block)) (h := t) (f := k0) (c := b-1)
      (by rw [lpos,vis]; omega)
    have few := pv_commits_before hp hX hf rows words (c := t/L.block) hg gw pv warp pb
    have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
    exact mma_done_lane hp hX hf safe rows init words hc (o := Object.done) (Or.inr rfl) lt rfl
      hwj hq gw (by rw [← lead2, cw]) (by dsimp only; omega)
      (.single (.inl (po_of_source_not_access rfl hjk lent (by rw [hwj]; rfl))))

/-- **The epilogue's load and an MMA writing one of its cells are ordered**: the MMA is done before
the load by the epilogue's poll of `o_final`. -/
public theorem ld_e_mma (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k0 a vals sh j w}
    (he : X.get (t,k0) = some ⟨2607,.tc (.ld a vals sh)⟩)
    (hm : X.MmaCell w (tcDataCell L t sh a j)) : WriteBefore L X w (t,k0) := by
  obtain ⟨pcw,d,s,acc,mask,gw,cw,-,-,-,-,kw⟩ := mma_write_cell hp hX hf base hm
  obtain ⟨gq,kq⟩ := w
  dsimp only at cw
  obtain ⟨jw,l,q,ac,sc,hjw,hpoll⟩ := Export.epilogue_event_poll hp hX hf he (fun _ => nofun)
    (by omega) (by omega)
  have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  exact .of_done (mma_done_final hp hX hf rows init gw (by
      rcases kw with ⟨j,h,-⟩ | ⟨j,h,-⟩
      · exact .inl ⟨j,h⟩
      · exact .inr ⟨j,h⟩) hpoll cw
    (.single (.inl (po_of_source_not_access rfl hjw lent (by rw [hpoll]; rfl)))))

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.PvStore -/

section

public section

/-! # A PV MMA and a rescale store are ordered

The PV MMA of block `b - 1` and the rescale store of round `r`: if `b ≤ r` the lane zero's output
poll of the round (before the round's rendezvous, which the store follows) observes a done commit
after the MMA; otherwise the MMA lane's poll of the probability slot observes the publication that
follows the store. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV MMA and a rescale store are ordered.** -/
theorem pv_store_order (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : PvStoreOrder L X := by
  intro x y pc d a s acc mask vals sh hx pv hy cta
  obtain ⟨g,k⟩ := x
  obtain ⟨t,sk⟩ := y
  simp only at cta
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hg := V5.Frame.lt_of_get hX hx
  obtain ⟨b,-,q1,bpos,-,-,warp,-⟩ := Mma.Export.pv_block hp hX hf base hx pv
  obtain ⟨lead,-⟩ := mma_leader hp hX hf hx
  simp only at lead warp
  have pvl : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545] := by
    obtain ⟨j,rfl⟩ := pv
    fin_cases j <;> decide
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have hz : g/L.block*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : g/L.block*L.block/L.block = g/L.block := by simp [hp.block]
  have lp : g/L.block*L.block%L.block < 128 := by rw [Nat.mul_mod_left]; omega
  have lt := Export.tc_data_lane hp hX hf hy (by rfl)
  have tc : isTcColl ⟨2328,.tc (.st a vals sh)⟩ = true := rfl
  obtain ⟨r,w,s1,-,s3,-⟩ := Export.st_round hp hX hf base hy tc (.inr rfl)
  have lent : sk < (X.tr t).length := (List.getElem?_eq_some_iff.mp hy).1
  rcases Nat.lt_or_ge r b with big | small
  · refine .inr ?_
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
    have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) k
    change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (g/L.block)) ((X.tr g).take k) =
      (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr g).take k)) at cnt
    rw [q1] at cnt
    have vis : (Object.prob (MbarRow.slot2 r)).visits b = (b+2-1-r%2)/2 := rfl
    have := store_before_mma hp hX hf safe base rows init words hc hy (.inr rfl) lt
      (by rw [cta]) s1 (k := k) (by rw [lead]; exact hk) (by
        rw [lead]; rw [cnt,vis]; omega)
    rw [lead] at this
    exact this
  · refine .inl ?_
    have nu : ∀ i ev, i < sk → X.get (t,i) = some ev → ∀ f, ev.kind ≠ .ub f :=
      fun i ev hi get => Frame5.noUbBefore_of_get hX hy i hi ev get
    simp only [show (2328 = 1009) = False from by decide,ite_false] at s3
    obtain ⟨jb,pcb,cb,hjb,hbar,hpcb,hmand⟩ := last_bar hX hp.block (t := t) nu (by omega)
    obtain ⟨ir,r1,r2,r3⟩ := bar_round_facts hp hX hf hbar hpcb
    have bp : barPos pcb ≤ 3 := by unfold barPos; split_ifs <;> omega
    have ir_r : ir = r := by omega
    subst ir_r
    obtain ⟨ib,cb',hb2,ord,p1,p2⟩ := peer_bar hp hX hf safe (t := t) (h := g/L.block*L.block)
      hpcb hbar (by omega) lt lp (by rw [cz,cta])
    have cnt := Protocol.Scalar.count rows hz Object.done ib
    change V5.okPolls (Object.done.loc L (g/L.block*L.block/L.block))
      ((X.tr (g/L.block*L.block)).take ib) = Object.done.visits
      (V5.pollRound 2239 ((X.tr (g/L.block*L.block)).take ib)) at cnt
    rw [cz,p2,r2] at cnt
    have vis : Object.done.visits ir = ir := by simp [Object.visits,Object.width,Object.index]
    obtain ⟨j,pcj,pj,acq,scj,hjib,hw,hq⟩ := MbarRing.UnitHandoff.exists_poll
      (m := Object.done.loc L (g/L.block)) (h := g/L.block*L.block)
      (f := ib) (c := ir-1) (by rw [cnt,vis]; omega)
    have few := pv_commits_before hp hX hf rows words (c := g/L.block) hg hx pvl warp q1
    have po : baseCausality L X (g/L.block*L.block,j) (t,sk) :=
      Protocol.Shared.scratch_handoff hp hX hb2 hbar (by rw [cz,cta]) lp lt ord hjib hjb lent
    exact mma_done_before hp hX hf rows init words hc (o := Object.done)
      (Or.inr rfl) hw hq hx lead.symm (by dsimp only; omega) po

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.QkStoreRound -/

section

public section

/-! # A QK MMA and a probability store of one score buffer are ordered, by the rounds

The QK MMA of block `b` and the probability store of round `r` with `b % 2 = r % 2` (the same
buffer): if `b / 2 ≤ r / 2` the store's thread's round polled the score slot, and lane zero's poll
of the round (before the round's rendezvous, which the store follows) observes a commit of
the slot after the MMA; otherwise the MMA lane's poll of the probability slot observes the
publication that follows the store. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The address of a probability store of round `r`**: the buffer `r % 2`. -/
theorem pst_address {a vals sh r w c} {L : Launch}
    (sta : tcStatic (.st a vals sh) = Lib.opStatic L c 1009 r w) : a % 2^21 = r%2*128 := by
  simp only [tcStatic,Lib.opStatic,Lib.bcastOffset] at sta
  simp at sta
  obtain ⟨rfl,-⟩ := sta
  omega

/-- **A QK MMA and a probability store of one buffer are ordered, by the rounds**: the MMA of
block `b` is done before the store of round `r` if `b / 2 ≤ r / 2`, and the store is done before the
MMA otherwise. -/
theorem qk_store_round (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    {x y : EvId} {pc d a : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {vals : List Value} {sh : TcShape}
    (hx : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) (qk : ∃ j : Fin 8, pc = Lib.qkIssue j)
    (hy : X.get y = some ⟨1009, .tc (.st a vals sh)⟩) (cta : x.1 / L.block = y.1 / L.block)
    (hd : d = a % 2 ^ 21) :
    ∃ b r, V5.pollRound 2462 ((X.tr x.1).take x.2) = b + 1 ∧
      V5.pollRound 1257 ((X.tr y.1).take y.2) = r + 1 ∧ b % 2 = r % 2 ∧
      ((b / 2 ≤ r / 2 ∧ DoneBefore L X x y) ∨ (r / 2 < b / 2 ∧ StoreDoneBefore L X y x)) := by
  obtain ⟨g,k⟩ := x
  obtain ⟨t,sk⟩ := y
  simp only at cta
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hg := V5.Frame.lt_of_get hX hx
  obtain ⟨b,hdb,q1,q2,warp,-⟩ := Mma.Export.qk_block hp hX hf base hx qk
  have qkl : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498] := by
    obtain ⟨j,rfl⟩ := qk
    fin_cases j <;> decide
  obtain ⟨lead,-⟩ := mma_leader hp hX hf hx
  simp only at lead warp
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have hz : g/L.block*L.block < L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cz : g/L.block*L.block/L.block = g/L.block := by simp [hp.block]
  have lp : g/L.block*L.block%L.block < 128 := by rw [Nat.mul_mod_left]; omega
  have lt := Export.tc_data_lane hp hX hf hy (by rfl)
  have tc : isTcColl ⟨1009,.tc (.st a vals sh)⟩ = true := rfl
  obtain ⟨r,w,s1,-,s3,sta⟩ := Export.st_round hp hX hf base hy tc (.inl rfl)
  have haddr := pst_address sta
  have par : b%2 = r%2 := by omega
  have lent : sk < (X.tr t).length := (List.getElem?_eq_some_iff.mp hy).1
  rcases Nat.lt_or_ge (r/2) (b/2) with big | small
  · refine ⟨b, r, q1, s1, par, .inr ⟨big, ?_⟩⟩
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
    have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) k
    change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (g/L.block)) ((X.tr g).take k) =
      (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr g).take k)) at cnt
    rw [q2] at cnt
    have vis : (Object.prob (MbarRow.slot2 r)).visits (b-1) = (b-1+2-1-r%2)/2 := rfl
    have := store_before_mma hp hX hf safe base rows init words hc hy (.inl rfl) lt
      (by rw [cta]) s1 (k := k) (by rw [lead]; exact hk) (by
        rw [lead]; rw [cnt,vis]; omega)
    rw [lead] at this
    exact this
  · refine ⟨b, r, q1, s1, par, .inl ⟨small, ?_⟩⟩
    simp only [ite_true] at s3
    have few := qk_commits_before hp hX hf rows words (c := g/L.block) (s := MbarRow.slot2 r)
      hg hx qkl warp q1 (by show r%2 = b%2; omega)
    exact mma_before_pst hp hX hf safe rows init words hx hy lt cta s1 s3 (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.QkStore -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A QK MMA and a probability store of one buffer are ordered.** -/
theorem qk_store_order (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : QkStoreOrder L X := by
  intro x y pc d a s acc mask vals sh hx qk hy cta hd
  obtain ⟨_, _, _, _, _, h⟩ := qk_store_round hp hX hf safe base rows init hx qk hy cta hd
  exact h.imp (·.2) (·.2)

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.ARead -/

section

public section

/-! # A PV MMA's read of the probabilities is ordered with every writer of its cells

The PV MMA of block `m` (state `b = m + 1`) reads the first 64 columns of the score buffer of parity
`m % 2`, eight columns at a time. Its writers are the QK MMAs and the probability stores of that
buffer: those of blocks (rounds) at most `m` are done before it, the others are after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar
open PTX.V5.Core (countP_take_mono)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A QK MMA of an earlier block of the same buffer is written before a PV MMA's A read.** -/
public theorem qk_wb_pv (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) {g kp kq pc pcw dst dw b b2 : Nat} {s sw : OperandSpec} {acc aw : Bool}
    {mask mw : List Nat}
    (hg : g < L.threads) (he : X.get (g,kp) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (gw : X.get (g,kq) = some ⟨pcw,.tc (.mma dw sw aw mw)⟩)
    (hq : ∃ j : Fin 8, pcw = Lib.qkIssue j) (pb : V5.pollRound 2510 ((X.tr g).take kp) = b)
    (one : 1 ≤ b) (q1 : V5.pollRound 2462 ((X.tr g).take kq) = b2+1)
    (warp2 : g%L.block/32 = 7) (par : b2%2 = (b-1)%2) (early : b2 < b) :
    WriteBefore L X (g,kq) (g,kp) := by
  refine WriteBefore.of_done ?_
  have few := qk_commits_before hp hX hf rows words (c := g/L.block)
    (s := MbarRow.slot2 (b-1)) hg gw (by
      obtain ⟨j0,rfl⟩ := hq
      fin_cases j0 <;> decide) warp2 q1 (by show (b-1)%2 = b2%2; omega)
  exact qk_before_pv hp hX hf rows init words gw he pb one (by omega)

/-- **A PV MMA's A read and a writer of its cells are ordered.** -/
public theorem a_read_order (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {r w : EvId} {cell : Cell}
    (hr : X.MmaACell r cell) (hw : TmemWrite L X w cell) :
    r = w ∨ WriteBefore L X w r ∨ ReadBefore L X .a r w := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨g,kp⟩ := r
  obtain ⟨d,s,acc,mask,index,b0,⟨pc,he⟩,hac⟩ := id hr
  obtain ⟨-,lo,hi,b',qk|pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j,-,-,none,-⟩ := qk
    simp [aCell,none] at hac
  obtain ⟨j,hpcj,-,-,-⟩ := pv
  obtain ⟨b,-,pb,one,p2462,⟨j',hat⟩,warp,-⟩ := Mma.Export.pv_block hp hX hf base he ⟨j,hpcj⟩
  obtain ⟨hcta,hlo,hhi⟩ := mma_a_range hp hX hf base he hat hr
  simp only at hcta
  have hg := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have hj8 := j'.isLt
  have lent : kp < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hm | hs
  · obtain ⟨pcw,dw,sw,aw,mw,gw,cw,l1,h1,-,-,kw⟩ := mma_write_cell hp hX hf base hm
    obtain ⟨gq,kq⟩ := w
    simp only at cw
    rcases kw with ⟨jq,hpq,hdq,-⟩ | ⟨-,-,hd,-⟩
    · obtain ⟨b2,hd2,q1,q2,warp2,-⟩ := Mma.Export.qk_block hp hX hf base gw ⟨jq,hpq⟩
      have cta : gq/L.block = g/L.block := by rw [← cw, hcta]
      have thr : g = gq := (mma_thread hp hX hf he gw cta.symm)
      subst thr
      have par : b2%2 = (b-1)%2 := by omega
      rcases Nat.lt_or_ge b2 b with early | late
      · exact .inr (.inl (qk_wb_pv hp hX hf rows init words hg he gw ⟨jq,hpq⟩ pb one q1 warp2
          (by omega) early))
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        have lt : kp < kq := by
          by_contra! le
          have ne : kq ≠ kp := by
            rintro rfl
            rw [gw] at he
            simp only [Option.some.injEq, Event.mk.injEq] at he
            obtain ⟨rfl,-⟩ := he
            have : Lib.qkIssue jq = Lib.pvIssue j := hpq.symm.trans hpcj
            revert this; fin_cases jq <;> fin_cases j <;> decide
          have mono := countP_take_mono (V5.okPollAt 2462) (X.tr g) le
          change V5.pollRound 2462 _ ≤ V5.pollRound 2462 _ at mono
          omega
        exact Pipelined.of_aRead_po ⟨pc,he⟩ (by rw [hat]; rfl) ⟨pcw,gw⟩ hg rfl lt
    · omega
  · obtain ⟨gq,kq⟩ := w
    obtain ⟨lt,tt,kw⟩ := st_write_cell hp hX hf base hs
    simp only at lt tt
    rcases kw with ⟨a,vals,ba,wd,jj,hy,rfl,hb,hj,hc'⟩ | ⟨a,vals,wd,jj,hy,rfl,hj,hc'⟩
    · obtain ⟨c1,c2,c3⟩ := p_cols (L := L) (g := gq) (w := wd) hb hj
      simp only at hc'
      rw [← hc'] at c1 c2 c3
      have cta : gq/L.block = g/L.block := by
        obtain ⟨-,hs2⟩ := hs
        rw [← c3, hcta]
      have tc : isTcColl ⟨1009,.tc (.st (ba+wd*2^21) vals (.s16x32bx2 32))⟩ = true := rfl
      obtain ⟨rs,wst,s1,-,s3,sta⟩ := Export.st_round hp hX hf base hy tc (.inl rfl)
      have haddr := pst_address sta
      have par : rs%2 = (b-1)%2 := by omega
      simp only [ite_true] at s3
      rcases Nat.lt_or_ge rs b with early | late
      · refine .inr (.inl (.inr (.inl ?_)))
        have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 rs)) kp
        change V5.okPolls ((Object.prob (MbarRow.slot2 rs)).loc L (g/L.block)) ((X.tr g).take kp) =
          (Object.prob (MbarRow.slot2 rs)).visits (V5.pollRound 2510 ((X.tr g).take kp)) at cnt
        rw [pb] at cnt
        have vis : (Object.prob (MbarRow.slot2 rs)).visits b = (b+2-1-rs%2)/2 := rfl
        obtain ⟨lead,-⟩ := mma_leader hp hX hf he
        simp only at lead
        have := store_before_mma hp hX hf safe base rows init words hc hy (.inl rfl) lt
          cta s1 (k := kp) (by rw [lead]; exact lent) (by rw [lead,cnt,vis]; omega)
        rw [lead] at this
        exact this
      · refine .inr (.inr (.inr (.inl ?_)))
        have few := pv_scores_before hp hX hf rows words (c := g/L.block)
          (s := MbarRow.slot2 rs) hg warp p2462 (by show rs%2 = (b-1)%2; omega)
        exact mma_before_pst hp hX hf safe rows init words he hy lt cta.symm s1 s3 (by omega)
    · obtain ⟨c1,c2,c3⟩ := o_cols (L := L) (g := gq) (w := wd) hj
      simp only at hc'
      rw [← hc'] at c1 c2 c3
      omega

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.LdOrderS -/

section

public section

/-! # A score load is ordered with every writer of its cells

The load of round `r` (pc 1265) reads the 128 columns of the score buffer of parity `r % 2`, 64
registers per lane. Its writers are the QK MMAs of that buffer and the probability stores of the
buffer by the lanes of its warp. A QK MMA of a block at most `r` is done before the load by the
load's own poll of the score slot; a later one follows the load's wait through lane zero's
publication. A store of an earlier round is before the load, and a store of the round or a later
one after it, by the mandatory rendezvous between them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The cell of a score load's register**: of its round's score buffer. -/
public theorem ld_s_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k0 a vals sh j}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (hj : j < vals.length) :
    ∃ r, j < 64 ∧ t%L.block < 128 ∧ V5.pollRound 1257 ((X.tr t).take k0) = r+1 ∧
      Softmax.Export.mandatory ((X.tr t).take k0) + 2 = 4*r + (if r = 0 then 2 else 0) ∧
      tcDataCell L t sh a j = ⟨t/L.block, t%L.block/32%4*32 + laneOf L t % 16,
        r%2*128 + (if laneOf L t < 16 then 0 else 64) + j⟩ := by
  have lt := Export.tc_data_lane hp hX hf he (by rfl)
  have tc : isTcColl ⟨1265,.tc (.ld a vals sh)⟩ = true := rfl
  obtain ⟨r,wd,s1,-,s3,sta,-⟩ := Export.ld_round hp hX hf base he tc (.inl rfl)
  obtain ⟨i,kk,hk4,-,hsh,hlen⟩ := ld_static hp hX hf base he
  simp only [tcStatic,Lib.opStatic,Lib.bcastOffset] at sta
  simp at sta
  obtain ⟨rfl,-⟩ := sta
  obtain rfl := hsh
  refine ⟨r,by omega,lt,s1,by simpa using s3,?_⟩
  exact cell_split L t (r%2*128) 64 ((Lib.word wd).toNat%4) j (by omega)

/-- **The load of round `r` follows its poll of the score slot with `r / 2` earlier polls.** -/
public theorem ld_s_poll (rows : MbarRows Q L X) {t k0 r}
    (ht : t < L.threads) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r+1) :
    ∃ jp pcj pj acq scj, jp < k0 ∧
      X.get (t,jp) = some ⟨pcj,.wait ((Object.score (MbarRow.slot2 r)).loc L (t/L.block)) pj true
        acq scj⟩ ∧
      V5.okPolls ((Object.score (MbarRow.slot2 r)).loc L (t/L.block)) ((X.tr t).take jp) = r/2 := by
  have lpos := Protocol.Scalar.count rows ht (Object.score (MbarRow.slot2 r)) k0
  change V5.okPolls ((Object.score (MbarRow.slot2 r)).loc L (t/L.block)) ((X.tr t).take k0) =
    (Object.score (MbarRow.slot2 r)).visits (V5.pollRound 1257 ((X.tr t).take k0)) at lpos
  rw [s1] at lpos
  have vis : (Object.score (MbarRow.slot2 r)).visits (r+1) = (r+1+2-1-r%2)/2 := rfl
  exact UnitHandoff.exists_poll (m := (Object.score (MbarRow.slot2 r)).loc L (t/L.block))
    (h := t) (f := k0) (c := r/2) (by rw [lpos,vis]; omega)

/-- **A QK MMA with at most `r / 2` earlier commits to the score slot is done before the score load
of round `r`**: by the load's own poll of the slot with `r / 2` earlier polls. -/
public theorem ld_qk_done (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh r gq kq pcw d s acc mask}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (lt : t%L.block < 128)
    (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r+1)
    (gw : X.get (gq,kq) = some ⟨pcw,.tc (.mma d s acc mask)⟩)
    (cw : t/L.block = gq/L.block)
    (few : ((X.tr gq).take kq).countP
      (commitsTo ((Object.score (MbarRow.slot2 r)).loc L (t/L.block))) ≤ r/2) :
    DoneBefore L X (gq,kq) (t,k0) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  obtain ⟨lead,-⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t/L.block) 7 = gq := by rw [cw]; exact lead
  obtain ⟨jp,pcj,pj,acq,scj,hjk,hwj,hq⟩ := ld_s_poll rows ht s1
  have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  exact mma_done_lane hp hX hf safe rows init words hc (o := Object.score (MbarRow.slot2 r))
    (Or.inl ⟨_,rfl⟩) lt rfl hwj hq gw (by rw [← lead2, cw]) few
    (.single (.inl (po_of_source_not_access rfl hjk lent (by rw [hwj]; rfl))))

/-- **A probability store of a cell of a score load** is of a round of its buffer's parity: of an
earlier round and before the load, or of a later one and after it. -/
public theorem ld_s_pst (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {t k0 a vals sh j w}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (hj : j < vals.length)
    (hs : StoreCell L X w (tcDataCell L t sh a j)) :
    ∃ r r', V5.pollRound 1257 ((X.tr t).take k0) = r+1 ∧
      V5.pollRound 1257 ((X.tr w.1).take w.2) = r'+1 ∧
      r'%2 = r%2 ∧
        ((r' < r ∧ WriteBefore L X w (t,k0)) ∨ (r ≤ r' ∧ ReadBefore L X .ld (t,k0) w)) := by
  have ht := V5.Frame.lt_of_get hX he
  obtain ⟨r,hj64,lt,s1,s3,cellEq⟩ := ld_s_cell hp hX hf base he hj
  rw [cellEq] at hs
  have nuk := Frame5.noUbBefore_of_get hX he
  obtain ⟨gq,kq⟩ := w
  obtain ⟨lt',tt',kw⟩ := st_write_cell hp hX hf base hs
  dsimp only at lt' tt'
  rcases kw with ⟨a',vals',ba,wd',jj,hy,ha',hb,hj',hc'⟩ | ⟨a',vals',wd',jj,hy,ha',hj',hc'⟩
  swap
  · exfalso
    obtain ⟨c1,-,-⟩ := o_cols (L := L) (g := gq) (w := wd') hj'
    rw [ha'] at hc'
    rw [← hc'] at c1
    dsimp only at c1
    split_ifs at c1 <;> omega
  rw [ha',cell_split L gq ba 32 wd' jj (by omega)] at hc'
  simp only [TcMma.Cell.mk.injEq] at hc'
  obtain ⟨hcta,hrow,hcol⟩ := hc'
  unfold laneOf at hrow hcol
  have tcs : isTcColl ⟨1009,.tc (.st a' vals' (.s16x32bx2 32))⟩ = true := rfl
  obtain ⟨r',w'',s1',-,s3',sta'⟩ := Export.st_round hp hX hf base hy tcs (.inl rfl)
  have haddr := pst_address sta'
  have warp : t%L.block/32 = gq%L.block/32 := by omega
  have sw : SameWarp L gq t := ⟨⟨V5.Frame.lt_of_get hX hy,ht,by omega⟩,warp.symm⟩
  have swt : SameWarp L t gq := ⟨⟨ht,V5.Frame.lt_of_get hX hy,by omega⟩,warp⟩
  have hbr : ba = r'%2*128 := by omega
  have par : r'%2 = r%2 := by split_ifs at hcol <;> omega
  have lenk : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  have lenq : kq < (X.tr gq).length := (List.getElem?_eq_some_iff.mp hy).1
  rcases Nat.lt_or_ge r' r with early | late
  · refine ⟨r,r',s1,s1',par,.inl ⟨early,.inr (.inl ⟨⟨_,_,_,1009,hy⟩,.inr (.inl ⟨sw,.inl ?_,
      ⟨_,_,_,1009,hy⟩,⟨_,_,_,1265,he⟩⟩)⟩)⟩⟩
    refine (mandatory_handoff hp hX hf safe hy lt' lt (by omega) lenk
      (fun u ev hu' get => nuk u hu' ev get) ?_).2.1
    simp at s3'
    by_cases h0 : r = 0 <;> simp [h0] at s3 <;> omega
  · refine ⟨r,r',s1,s1',par,.inr ⟨late,.inr ⟨swt,.inl ?_,⟨_,_,_,1265,he⟩,⟨_,_,_,1009,hy⟩⟩⟩⟩
    refine (mandatory_handoff hp hX hf safe he lt lt' (by omega) lenq
      (fun u ev hu' get => Frame5.noUbBefore_of_get hX hy u hu' ev get) ?_).2.1
    simp at s3'
    by_cases h0 : r = 0 <;> simp [h0] at s3 <;> omega


/-- **A QK MMA of a later pair of blocks follows the score load**: the MMA waits for the softmax's
release of the buffer, which follows the load's wait. -/
public theorem ld_s_late (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh r gq kq pcw d s acc
      mask b}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (lt : t%L.block < 128)
    (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r+1)
    (gw : X.get (gq,kq) = some ⟨pcw,.tc (.mma d s acc mask)⟩) (cw : t/L.block = gq/L.block)
    (q2 : V5.pollRound 2510 ((X.tr gq).take kq) = b-1) (par : b%2 = r%2) (big : r/2 < b/2) :
    WaitBefore L X .waitLd (t,k0) (gq,kq) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  obtain ⟨lead,-⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t/L.block) 7 = gq := by rw [cw]; exact lead
  have hg := V5.Frame.lt_of_get hX gw
  have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) kq
  change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (gq/L.block)) ((X.tr gq).take kq) =
    (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr gq).take kq)) at cnt
  rw [q2,← cw] at cnt
  have vis : (Object.prob (MbarRow.slot2 r)).visits (b-1) = (b-1+2-1-r%2)/2 := rfl
  have hk : kq < (X.tr gq).length := (List.getElem?_eq_some_iff.mp gw).1
  have := ld_before_mma hp hX hf safe base rows init words hc he (.inl rfl) lt rfl s1
    (k := kq) (by rw [lead2]; exact hk) (by rw [lead2,cnt,vis]; omega)
  rw [lead2] at this
  exact this

/-- **A score load and a writer of one of its cells are ordered.** -/
public theorem ld_s_order (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh j w}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (hj : j < vals.length)
    (hw : TmemWrite L X w (tcDataCell L t sh a j)) :
    WriteBefore L X w (t,k0) ∨ ReadBefore L X .ld (t,k0) w := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  obtain ⟨r,hj64,lt,s1,s3,cellEq⟩ := ld_s_cell hp hX hf base he hj
  rw [cellEq] at hw
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have nuk := Frame5.noUbBefore_of_get hX he
  rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hm | hs
  · obtain ⟨pcw,d,s,acc,mask,gw,cw,l1,h1,-,-,kw⟩ := mma_write_cell hp hX hf base hm
    obtain ⟨gq,kq⟩ := w
    dsimp only at cw l1 h1
    rcases kw with ⟨jq,hpq,hd,-⟩ | ⟨-,-,hd,-⟩
    swap
    · exfalso
      split_ifs at l1 h1 <;> omega
    obtain ⟨b,hdb,q1,q2,warp,-⟩ := Mma.Export.qk_block hp hX hf base gw ⟨jq,hpq⟩
    have qkl : pcw ∈ [2483,2486,2488,2490,2492,2494,2496,2498] := by
      obtain rfl := hpq
      fin_cases jq <;> decide
    obtain ⟨lead,-⟩ := mma_leader hp hX hf gw
    have lead2 : Protocol.KV.leader L X (t/L.block) 7 = gq := by rw [cw]; exact lead
    have hg := V5.Frame.lt_of_get hX gw
    have par : b%2 = r%2 := by split_ifs at l1 h1 <;> omega
    rcases Nat.lt_or_ge (r/2) (b/2) with big | small
    · exact .inr (.inl (ld_s_late hp hX hf safe base rows init he lt s1 gw cw q2 par big))
    · have few := qk_commits_before hp hX hf rows words (c := t/L.block)
        (s := MbarRow.slot2 r) hg gw qkl warp q1 (by show r%2 = b%2; omega)
      exact .inl (.inl (.inl (ld_qk_done hp hX hf safe rows init he lt s1 gw cw (by omega))))
  · obtain ⟨r1, r2, -, -, -, h⟩ := ld_s_pst hp hX hf safe base he hj (by rw [cellEq]; exact hs)
    exact Or.elim h (fun h => .inl h.2) fun h => .inr h.2

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.Reads -/

section

public section

/-! # Tensor Memory reads are ordered with the writes of their cells

An accumulator read of an MMA is a write of the same cell (`mma_read_write`), so it is ordered
with every other write as the writes are (`Tmem.writes_safe`): the MMA's side of an order of two
writes is a read order (`ReadBefore .acc`). An A read is a PV MMA's of the probabilities
(`a_read_order`). The kernel has no `tcgen05.shift`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An MMA's write ordered before another write orders its accumulator read before it. -/
theorem acc_order {r w : EvId} {pc d s a mask} (hr : X.get r = some ⟨pc,.tc (.mma d s a mask)⟩)
    (h : WriteBefore L X r w) : ReadBefore L X .acc r w := by
  rcases h with (h | h) | ⟨⟨_,_,_,pc',h⟩,-⟩ | ⟨-,-,_,_,_,_,_,⟨pc',h⟩,-⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · rw [hr] at h
    cases h
  · rw [hr] at h
    cases h

/-- **No Tensor Core read of a Tensor Memory cell is unordered with a write of it.** -/
public theorem reads_safe (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : ¬ ReadsUnsafe L X := by
  have hws : WritesSafe L X := not_not.mp
    (writes_safe hp hX hf base (qk_store_order hp hX hf safe base rows init)
      (pv_store_order hp hX hf safe base rows init))
  refine fun hn => hn (readsSafe_iff.mpr ⟨fun r w cell hr hw => ?_,
    fun r w cell hr hw => a_read_order hp hX hf safe base rows init hr hw,
    fun r w cell hr _ => ?_⟩)
  · have hrw := mma_read_write hp hX hf base hr
    obtain ⟨d,s,mask,row,col,⟨pc,he⟩,-⟩ := hr
    rcases hws r w cell (.inl hrw) hw with h | h | h
    · exact .inl h
    · exact .inr (.inr (acc_order he h))
    · exact .inr (.inl h)
  · obtain ⟨sp,hsp,-⟩ := hr
    exact (no_shift hX _ _ hsp).elim

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.LdOrder -/

section

public section

/-! # A load is ordered with every writer of its cells

The three loads of the kernel by their site: the score load (pc 1265), the accumulator load of a
round (pc 2260) and the epilogue's accumulator load (pc 2607). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every writer of a cell of a load is ordered with it.** -/
public theorem ld_order (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 pc a vals sh j w}
    (he : X.get (t,k0) = some ⟨pc,.tc (.ld a vals sh)⟩)
    (hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 2607) (hj : j < vals.length)
    (hw : TmemWrite L X w (tcDataCell L t sh a j)) :
    WriteBefore L X w (t,k0) ∨ ReadBefore L X .ld (t,k0) w := by
  rcases hpc with rfl|rfl|rfl
  · exact ld_s_order hp hX hf safe base rows init he hj hw
  all_goals
    rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hm | hs
    swap
    · exact ld_o_store hp hX hf base he (by omega) hj hs
  · exact ld_o_pv hp hX hf safe base rows init he hj hm
  · exact .inl (ld_e_mma hp hX hf rows init base he hm)

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.DecisionBound -/

section

-- domain: valid-rows
public section

/-! # A rescale decision of a round does not skip when a row's factor is below one

The decision's four scratch words are the minima of the four warps' butterflies in the decision's
round; the warp of the row holds a word at most the row's factor, the first-stage word of the
row's lane in either half. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Shared Softmax.Export Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A factor that is not one is below one. -/
theorem fold_al_lt (Q : Params) (L : Launch) (c b row : Nat) (ne : foldAl Q L c b row ≠ 1) :
    foldAl Q L c b row < 1 := by
  unfold foldAl SoftRow.stepAlpha at ne ⊢
  split_ifs at ne ⊢ with h
  · exact absurd rfl ne
  · have lt : SoftFold.alphaLog2 (Q.scale * log2eF32) (SoftRow.kSt Q ((L.ctaidOf c).get .z)
        ((L.ctaidOf c).get .x) (row / 6) ((L.ctaidOf c).get .y * 6 + row % 6) 0 b).m
        (max (SoftRow.kSt Q ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
          ((L.ctaidOf c).get .y * 6 + row % 6) 0 b).m (SoftFold.blockMax (SoftRow.kBlk Q
            ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x) (row / 6)
            ((L.ctaidOf c).get .y * 6 + row % 6) 0 b))) < ((-8 : ℝ) : EReal) :=
      not_le.mp h
    generalize SoftFold.alphaLog2 _ _ _ = a at lt ⊢
    induction a using EReal.rec with
    | bot => simp [SoftFold.pow2]
    | coe r =>
      have : r < -8 := EReal.coe_lt_coe_iff.mp lt
      simp only [SoftFold.pow2, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    | top => exact absurd lt (by simp)

/-- **The first-stage word of a lane at the shuffle count of the round is the row's factor.** -/
theorem leaf_bound (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hB : ∀ g, BiasEv Q L g X) (hS : ∀ g, ScoreEv Q L g X) {y b row : Nat}
    (lane : y % L.block < 128) (hrow : softRow (y % L.block) = row)
    (valid : QRowValid Q L (y / L.block) row) {j : Nat} {a r : Value} (st : Stage X 0 y j a r)
    (cnt : ((X.tr y).take j).countP Execution.isShfl =
      1 + Iface.preloadCount Q L (y / L.block) + shflBase b + 3) :
    ∀ x : ℝ, Rd a x → (x : EReal) ≤ ((foldAl Q L (y / L.block) b row : ℝ) : EReal) := by
  intro x hx
  obtain ⟨R, -, c, hr⟩ := stage0_ev hp hX hf hB hS lane st
  have e : R = b := by
    have h1 : shflBase R = shflBase b := by omega
    rcases lt_trichotomy R b with h | h | h
    · have := shflBase_lt h; omega
    · exact h
    · have := shflBase_lt h; omega
  subst e
  subst hrow
  have h2 := hr valid
  have : x = foldAl Q L (y / L.block) R (softRow (y % L.block)) := by
    have := hx.symm.trans h2
    exact (Option.some.inj this |> Except.ok.inj |> EReal.coe_eq_coe_iff.1)
  rw [this]

/-- **A scratch read of round `b` rebuilds to the minimum of the last stage's words of a lane of the
warp its index modulo four names**, whose stage events are at the round's shuffle counts. -/
theorem slot_facts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (agree : ∀ n, StoreAgree L X n) (equal : WarpStoresEqual L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    (hB : ∀ g, BiasEv Q L g X) (hS : ∀ g, ScoreEv Q L g X) {gi ji b : Nat} {ac : Acc}
    {bs : List (Option Byte)} (read : X.get (gi, ji) = some ⟨2252, .rd ac bs⟩)
    (hb : V5.pollRound 1257 ((X.tr gi).take ji) = b + 1) :
    ∃ h j' a' r', loadWord bs = minWord a' r' ∧ Stage X 3 h j' a' r' ∧ h % L.block < 128 ∧
      h / L.block = gi / L.block ∧ h % L.block / 32 % 4 = gi % L.block % 4 ∧
      ((X.tr h).take j').countP Execution.isShfl =
        1 + Iface.preloadCount Q L (gi / L.block) + shflBase b + 3 + 3 := by
  obtain ⟨v, h, j', a', r', hv, -, e, st, cta, warp, round⟩ :=
    scratch_min hp hX hf agree equal hR read
  have lane : h % L.block < 128 := by
    obtain ⟨ok, get⟩ := st
    exact data_site hp hX get (fun _ => nofun) (by show 574 < 2242 + 2 * 3; omega)
      (by show 2242 + 2 * 3 < 2331; omega)
  obtain ⟨j0, a0, r0, s0, e1, c1, p1⟩ := stage_origin hp hX 3 le_rfl h j' a' r' st
  obtain ⟨R, pr, cn, -⟩ := stage0_ev hp hX hf hB hS lane s0
  have eR : R = b := by omega
  refine ⟨h, j', a', r', ?_, st, lane, cta, warp, ?_⟩
  · unfold loadWord
    rw [hv]
    exact e
  · rw [c1, cn, eR, cta]

private theorem xor_half : ∀ a < 32, ∀ t < 16, (a ^^^ (a / 16 * 16 + t)) < 16 := by
  decide +kernel

/-- The lane of the row in the half of `h`: the same warp and half, and the row's position. -/
private theorem leaf_lane (hb : L.block = 256) {h row : Nat} (lane : h % L.block < 128)
    (hw : h % L.block / 32 % 4 = row / 16) (_hr : row < 64) :
    ∃ y, y % L.block < 128 ∧ y / L.block = h / L.block ∧ softRow (y % L.block) = row ∧
      Cover 4 h y := by
  refine ⟨h - h % 32 + h % 32 / 16 * 16 + row % 16, ?_, ?_, ?_, ?_⟩
  · rw [hb] at lane ⊢
    omega
  · rw [hb]
    omega
  · unfold softRow
    rw [hb] at hw ⊢
    omega
  · have e : (h - h % 32 + h % 32 / 16 * 16 + row % 16) % 32 = h % 32 / 16 * 16 + row % 16 := by
      omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [e]
      exact xor_half _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
    · simp

/-- **A decision of a round in which a row's factor is below one does not skip.** -/
theorem decision_false (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (hS : ∀ g k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (hB : ∀ g, BiasEv Q L g X) (hSe : ∀ g, ScoreEv Q L g X) {g k b row : Nat} {a b' c' : _}
    {recv : Value} {ok : Bool} (get : X.get (g, k) = some ⟨2255, .shfl .bfly a b' c' recv ok⟩)
    (lane : g % L.block < 128) (hb : V5.pollRound 1257 ((X.tr g).take k) = b + 1) (hrow : row < 64)
    (valid : QRowValid Q L (g / L.block) row) (ne : foldAl Q L (g / L.block) b row ≠ 1) :
    rescaleSkip L a recv = false := by
  have blk : L.block = 256 := hp.block
  have hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2 := fun _ _ lane => roundWords_ni hp hX hf hS lane
  have agree : ∀ n, StoreAgree L X n := fun _ => StoreAgree.of_safe hX safe
  have equal : WarpStoresEqual L X := warp_stores_equal hp hX hf (alpha_agree hp hX hf)
  obtain ⟨bsOf, reads, hskip⟩ := decision_four hp hX hf get lane
  obtain ⟨j0, ac0, bs0, p0, ok0, hk0, rd0, sh0, -, -, -⟩ := rescale_data hp hX get
  subst hk0
  have lt1 := fold_al_lt Q L (g / L.block) b row ne
  have rg : V5.pollRound 1257 ((X.tr g).take j0) = b + 1 := by
    rw [← hb, poll_keep sh0 (by show 2253 ≠ 1257; omega),
      poll_keep rd0 (by show 2252 ≠ 1257; omega)]
  have claim : ∀ i < 4, ∃ x : ℝ, Rd (loadWord (bsOf i)) x ∧
      (i = row / 16 → (x : EReal) ≤ ((foldAl Q L (g / L.block) b row : ℝ) : EReal)) := by
    intro i hi
    obtain ⟨ji, aci, hrd, hcnt⟩ := reads i hi
    have cg : (g - g % 4 + i) / L.block = g / L.block := by rw [blk]; omega
    have rnd : V5.pollRound 1257 ((X.tr (g - g % 4 + i)).take ji) = b + 1 := by
      rw [← rg]
      exact (Softmax.Export.read_round hp hX hf rd0 hrd cg.symm (by simpa using hcnt.symm)).symm
    obtain ⟨h, j', a', r', hw, st, lane_h, cta, warp, cnt⟩ :=
      slot_facts hp hX hf agree equal hR hB hSe hrd rnd
    rw [hw]
    by_cases hiW : i = row / 16
    · obtain ⟨y, ly, cy, sy, cov⟩ := leaf_lane blk lane_h (by rw [warp, blk]; omega) hrow
      have cyg : y / L.block = g / L.block := by rw [cy, cta, cg]
      have H0 : ∀ j a r, Stage X 0 y j a r → ((X.tr y).take j).countP Execution.isShfl =
          1 + Iface.preloadCount Q L (g / L.block) + shflBase b + 3 →
          ∀ x : ℝ, Rd a x → (x : EReal) ≤ ((foldAl Q L (g / L.block) b row : ℝ) : EReal) := by
        intro j a r st0 cnt0 x hx
        have := leaf_bound hp hX hf hB hSe ly sy (by rw [cyg]; exact valid) st0
          (by rw [cyg]; exact cnt0) x hx
        rwa [cyg] at this
      obtain ⟨⟨x, hx⟩, f⟩ := store_cover hp hX hf hR H0 lane_h st (by rw [cnt, cg])
      exact ⟨x, hx, fun _ => f cov x hx⟩
    · obtain ⟨⟨x, hx⟩, -⟩ := store_cover hp hX hf hR (y := 0) (v0 := ⊤) (C := 1 +
        Iface.preloadCount Q L (g / L.block) + shflBase b + 3) (fun _ _ _ _ _ _ _ => le_top)
        lane_h st (by rw [cnt, cg])
      exact ⟨x, hx, fun h => absurd h hiW⟩
  choose! xs hxs using claim
  have hW : row / 16 < 4 := by omega
  have xW : xs (row / 16) < 1 := lt_of_le_of_lt
    (EReal.coe_le_coe_iff.mp ((hxs _ hW).2 rfl)) lt1
  have bound : ∀ i < 4, min (min (xs 0) (xs 2)) (min (xs 1) (xs 3)) ≤ xs i := by
    intro i hi
    interval_cases i <;> simp [min_le_iff]
  rw [hskip]
  exact skip_false (rd_min (hxs 0 (by omega)).1 (hxs 2 (by omega)).1)
    (rd_min (hxs 1 (by omega)).1 (hxs 3 (by omega)).1) (lt_of_le_of_lt (bound _ hW) xW)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end
