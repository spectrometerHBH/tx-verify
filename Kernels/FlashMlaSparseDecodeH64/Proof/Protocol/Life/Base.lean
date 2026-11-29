-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.SharedLifetime
public import Lemmas.Kernel.ExitChain
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Mma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Lemmas.Kernel.SharedEnabled
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Bar
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Rounds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Slots
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Mbar
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.Bar0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.InitFirst
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Dequant.Observe
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticPoll
import Lemmas.Kernel.SharedLifetime
import Lemmas.Async.AsyncOrigins
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar.SyncId
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Dealloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Bar12
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.StageOnce
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Dequant.Final
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TensorOrigin
import Lemmas.Kernel.StoreDrain

public section
-- Merged from Def.lean
/-! # The asynchronous uses of shared memory whose end is the protocols'

Each statement is about the trace of one execution: an operation issued by a lane of CTA `c`
finishes before an exit of `c` once `c` has exited (`SharedFinished`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

/-- **A tensor load's arrival finishes before its CTA exits** (a gather: the dequant lanes' polls
of `rawReady`; the query load: the poll of `qTma`). -/
@[expose]
def LoadNotified (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.notify .load)) (i.1 / L.block)

/-- **A query load's arrival finishes before its CTA exits** (the MMA lane's tensor loads of the
query tile: the poll of `qTma` at pc 1931 observes them). -/
@[expose]
def QueryNotified (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ g k pc a (s : TensorCopy.Spec), X.get (g, k) = some ⟨pc, .tensorIssue a s⟩ →
    MbarRow.MmaAt L g pc → CtaExited L X (g / L.block) →
    SharedFinished L K A X (.async (g, k) (.notify .load)) (g / L.block)

/-- **A Tensor Core MMA or copy finishes before its CTA exits** (the last `svDone` commit that
warpgroup 0's poll at pc 1184 observes tracks it). -/
@[expose]
def MmaFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i, ((∃ d s acc mask, X.MmaIssue i d s acc mask) ∨ ∃ cp, X.CpIssue i cp) →
    CtaExited L X (i.1 / L.block) → SharedFinished L K A X (.async i .mmaDone) (i.1 / L.block)

/-- **A commit's arrival finishes before its CTA exits.** -/
@[expose]
def CommitFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i s rank m, X.Commit i s → TcCommit.target s rank = some m → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.tcNotify rank)) (i.1 / L.block)

/-- **A tensor store's source reads finish before its CTA exits.** -/
@[expose]
def StoreFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorStore.Spec), X.TensorStoreIssue i a s → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i .readsDone) (i.1 / L.block)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Exit.lean
/-! # The exit that follows an event of an exited CTA -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **An event that is no exit is followed, in its lane, by the lane's exit** once its CTA
exited. -/
theorem exit_after (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (he : X.get i = some e) (hne : e.kind ≠ .exit) (hx : CtaExited L X (i.1 / L.block)) :
    ∃ finish, OwnerExit L X (i.1 / L.block) finish ∧ TraceBefore X i finish := by
  have hg := Frame.lt_of_get hX he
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

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Obs.lean
/-! # An observed update finishes before its observer exits

A successful poll `w` that observes the update `x` of an object (`WaitObserves`) is a canonical
spin: it resumes the lane's exit, so `x`'s completion is before that exit in the lifetime order of
the object (the object's order from `x` to `w`, then the dependency edge). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **A returned poll of an exited lane enables the lane's exit.** -/
theorem exit_after_poll (hX : Consistent L kernel Assumptions.all m X) {w : EvId} {mb : Loc}
    {tag parity : Nat} {acq : Bool} {scope : MbarScope}
    (hw : X.get w = some ⟨tag, .wait mb parity true acq scope⟩)
    (hx : CtaExited L X (w.1 / L.block)) : ∃ finish, OwnerExit L X (w.1 / L.block) finish ∧
      Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread finish, false) := by
  obtain ⟨finish, he, htrace⟩ := exit_after hX hw (by simp) hx
  obtain ⟨_, hspin⟩ := poll_canonical hX hw
  exact ⟨finish, he, .single (DepStep.of_resumes L
    (Resumes.of_spin hw hspin htrace.1 htrace.2.1 htrace.2.2))⟩

/-- **An update a poll observes is enabled before an exit of the polling lane's CTA**: the
object's order from the update to the poll, then the dependency edge. -/
theorem observed_enabled (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedEnabled L kernel Assumptions.all X (w.1 / L.block) ref := by
  obtain ⟨⟨tag, parity, he⟩, i, j, ri, rj, _, hi, hid, _, hj, hjd, _, _, hij, _, _, _⟩ := hw
  have hp := object_record_present hX.tma (List.mem_of_getElem? hi)
  rw [hid] at hp
  obtain ⟨finish, hExit, hPath⟩ := exit_after_poll hX he hx
  exact ⟨hp, finish, hExit, .inl ⟨.mbar mb, trivial,
    .head (.inr (.inl ⟨rfl, rfl, i, j, ri, rj, hi, hid, hj, hjd, hij⟩))
      (Relation.TransGen.mono (fun _ _ => Or.inl) _ _ hPath)⟩⟩

/-- **An update a poll observes finishes before the polling lane's exit.** -/
theorem observed_finished (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X ref (w.1 / L.block) :=
  (observed_enabled hX hw hx).finished

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Wg0Poll.lean
/-! # A lane of warpgroup 0 that exited has made its poll of `svDone`

A lane of warpgroup 0 of an exited CTA made its barrier-12 event before its exit
(`wg0_exitBar12`) and, before it, its poll of `svDone` at pc 1184 (`wg0_bar12_poll`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.Flow PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A warpgroup-0 lane of an exited CTA polled `svDone` at pc 1184**: the lane `Y` of warpgroup 0
that is first in its CTA. -/
theorem exit_poll1184 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {y0 : Nat}
    (hy0 : y0 < L.threads) (hx : CtaExited L X (y0 / L.block)) :
    ∃ Y jw p, Y < L.threads ∧ Y / L.block = y0 / L.block ∧ warp L Y < 4 ∧
      X.get (Y, jw) = some ⟨1184, .wait (mbarLoc L (y0 / L.block)
        (.svDone (slot2 (blocksOf P L (y0 / L.block) - 1)))) p true true .cta⟩ := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  set y := y0 / L.block * L.block with hydef
  have hyc : y / L.block = y0 / L.block := by rw [hydef]; exact Nat.mul_div_cancel _ hb
  have hy : y < L.threads := by
    have : y ≤ y0 := Nat.div_mul_le_self _ _
    omega
  have hy4 : warp L y < 4 := by
    simp only [warp, tidOf_x_eq hp, hp.block, hydef]
    omega
  obtain ⟨pcx, hlast⟩ := hx y hy hyc
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hcnt := wg0_exitBar12 hp hX hFw hy4 hxy
  obtain ⟨j, pcj, hj, -⟩ := barId_nth hR hy (id := 12) (c := 0) (by omega)
  obtain rfl := wg0_bar12_pc hp hX hFw hy4 hj
  obtain ⟨jw, p, -, hpoll⟩ := wg0_bar12_poll hp hX hFw hy4 hj
  rw [hyc] at hpoll
  exact ⟨y, jw, p, hy, hyc, hy4, hpoll⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Mma.lean
/-! # An MMA or copy finishes before its CTA exits

Warpgroup 0's lane 0 of the CTA exits, so it made its barrier-12 event (`wg0_exitBar12`) and,
before it, its poll of `svDone` at pc 1184 (`wg0_bar12_poll`), which observes the notification of
the MMA lane's last commit, and that commit tracks every MMA and copy of the lane
(`svDone_done`). The poll is a canonical spin that resumes the lane's exit. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.Flow PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : BarRows P L X) (hMb : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hMb hI hB hN

/-- **Every MMA and copy finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_mma : MmaFinished L kernel Assumptions.all X := by
  intro i hi hx
  obtain ⟨y0, i0⟩ := i
  obtain ⟨pc0, k0, hx0, hk0⟩ : ∃ pc0 k0, X.get (y0, i0) = some ⟨pc0, .tc k0⟩ ∧
      ((∃ b sp acc mask, k0 = .mma b sp acc mask) ∨ ∃ cs, k0 = .cp cs) := by
    rcases hi with ⟨b, sp, acc, mask, pc0, hx0⟩ | ⟨cs, pc0, hx0⟩
    · exact ⟨pc0, _, hx0, .inl ⟨b, sp, acc, mask, rfl⟩⟩
    · exact ⟨pc0, _, hx0, .inr ⟨cs, rfl⟩⟩
  obtain ⟨hatm, h1853⟩ := TmRace.mma_role hp hX hFw hx0 hk0
  have hgm : y0 = mmaLane L X (y0 / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx0 (fun _ h => by cases h) ⟨hatm, h1853⟩
  have hgm' : mmaLane L X (y0 / L.block) = y0 := hgm.symm
  have hy0 : y0 < L.threads := Frame.lt_of_get hX hx0
  obtain ⟨y, jw, p, hy, hyc, hy4, hpoll⟩ := exit_poll1184 hp hX hFw hR hy0 hx
  obtain ⟨hobs, -⟩ := svDone_done (pc0 := pc0) (i0 := i0) hp hX hFw hMb hI hB hN hy4
    (by rw [hgm']) hpoll (by rw [hgm']; exact hx0) (by rw [hgm']; exact hatm) h1853 hk0
  rw [hgm'] at hobs
  obtain ⟨finish, hOwn, hPath⟩ := exit_after_poll hX hpoll (by simpa only [hyc] using hx)
  obtain ⟨hd, hcb⟩ := CompletedBefore.of_observesMma (L := L) (K := kernel)
    (A := Assumptions.all) hX.tcCommit hobs hPath
  exact SharedFinished.of_completedBefore hd (by simpa only [hyc] using hOwn) hcb

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Store.lean
/-! # An output store's source reads finish before its lane exits

The assumption `storeDrain` (`Assumptions.lean`) selects the four output-store sites
(`tensor_store_origin`: a tensor store is at pc 1358, 1516, 1673 or 1831) and requires the
read completion of each selected store at its lane's exit (`TensorStore.ReadsDrainedBeforeExit`,
a constraint of every consistent execution). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A tensor store's source reads finish before its CTA exits.** -/
theorem life_store (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) : StoreFinished L kernel Assumptions.all X := by
  intro i a s hi hx
  obtain ⟨g, k⟩ := i
  obtain ⟨-, -, c, hc, hget, -⟩ := tensor_store_origin hp hX hFw hnu hi
  obtain ⟨finish, hfin, hb⟩ := exit_after hX hget (by simp) hx
  have hsel : TensorStore.Selected Assumptions.storeDrain.storeReadsBeforeExit X (g, k) := by
    refine ⟨_, a, s, hget, ?_⟩
    simp only [Assumptions.storeDrain]
    interval_cases c <;> decide
  have hmem : Assumptions.storeDrain ∈ Assumptions.all := by simp [Assumptions.all]
  have hd : TensorStore.ReadsDrainedBeforeExit Assumptions.storeDrain.storeReadsBeforeExit X :=
    hX.asm _ hmem
  exact SharedFinished.of_storeReadsDrained (A := Assumptions.all) (a := Assumptions.storeDrain)
    hmem hb hsel hfin hd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end
