-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma
public import Kernels.InklingRelDecode.Proof.Mma.Operands

/-! ## Mma.Export.Producer -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof PTX.V5.Progress PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A commit from block r. The successful wait ordinal distinguishes successive
uses of the same barrier by this lane. -/
@[expose] public def Issued (X : Execution) (g pc wait r : Nat) (obj : Loc) : Prop :=
  ∃ k sp, X.get (g,k)=some ⟨pc,.tc (.commit sp)⟩ ∧ sp.mbar=obj ∧
    V5.pollRound wait ((X.tr g).take k)=r+1

private def waitPc : LoopIssue → Nat | .score => 2462 | .empty | .done => 2510

private theorem short {Q L m X g r} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g<L.threads)
    (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g)) (hi : r<Lib.blocksOf Q L (g/L.block))
    (op : LoopIssue) (missing : ¬Issued X g op.commit.site.pc (waitPc op) r
      (op.commit.spec L g (op.iter r)).mbar) :
    threadTime (scheduleV Q L) X g≤op.slot r ∧ ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have issue {d k e} (get : X.get (g,k)=some e) (hs : Common.RoleView.AtMma Q L X g k d)
      (q : V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1)
      (p : V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2)
      (site : d.site=op.commit.site) (atR : d.i=op.iter r) : False := by
    have nu (f : Fault) : e.kind≠.ub f := by
      cases e with | mk p kd => rintro rfl; exact (hu.worker (by omega)).kind get _ rfl
    obtain ⟨pc, R, t, ins, o, hat, hc, fire⟩ :=
      Common.RoleView.atMma_fired hp hX hs get nu
    obtain ⟨s,i,v⟩ := d
    obtain rfl : s=op.commit.site := site
    obtain rfl : i=op.iter r := atR
    have kd := commit_shape (R := R) (v := v) hp hg op.commit hat hc fire
    have eq : e=⟨op.commit.site.pc,.tc (.commit (op.commit.spec L g (op.iter r)))⟩ := by
      cases e; congr 1
    apply missing
    refine ⟨k,_,eq ▸ get,rfl,?_⟩
    cases op with
    | score => exact q
    | empty | done => exact p
  apply Common.RoleView.mma_deadline_view hp hX hf words (hu.worker (by omega)) hg warp
    (by unfold LoopIssue.slot slotTime Lib.Slots.mma Lib.Slots.frame; omega)
    (op.before r) trivial (fun _ h => (LoopIssue.cut h).1)
  intro d k e get nu old hs inv ref hq hp' _
  refine ⟨fun eq => ?_, fun dn go => ?_⟩
  · obtain ⟨site, atR⟩ := (LoopIssue.cut old).2 eq
    exact issue get hs hq hp' site atR
  · have next := LoopIssue.before_next go old (fun read => by
      rw [ref_count ref read]; exact ⟨hi, Lib.iter_admitted hp hg⟩)
      (fun m i ld kd => (wins e (List.mem_of_getElem? get) m i ld kd).symm)
      (fun md a b c v ok kd => by
        obtain ⟨src, _, _, ins, _, _, hc, fire⟩ :=
          Common.RoleView.atMma_fired hp hX hs get nu
        have sh : Execution.isShfl e = true := by cases e with | mk p k => cases kd; rfl
        have code := Lib.fires_shfl_op fire sh
        have enabled : Lib.canShuffle d.site.pc = true := by simp [Lib.canShuffle, hc, code]
        have pcs (s : Site) : Lib.canShuffle s.pc = true → s.pc = 2464 ∨ s.pc = 2512 := by
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
        cases e with | mk pc k =>
          cases kd
          change pc = d.site.pc at src
          rw [broadcast_seven hp hX hf words warp get (src ▸ pcs d.site enabled)]
          decide)
      (issue get hs hq hp') inv
    refine ⟨next, ?_⟩
    obtain ⟨s, i, v⟩ := dn
    rintro rfl
    exact next

public theorem score_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2499 2462 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.sReady ⟨r%2,by omega⟩⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.scoreCommit r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .score missing

public theorem empty_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2546 2510 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.kvEmpty ⟨r%3,by omega⟩⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.emptyCommit r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .empty missing

public theorem done_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Issued X g 2548 2510 r
      ⟨.shared,g/L.block,L.sharedBase+Iface.oDone⟩) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.doneCommit (r+1) ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ :=
  short hp hX hf words hu hg warp wins hi .done missing

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Skip -/

section

public section

/-! # No broadcast of the MMA loop is skipped

The thread machine counts the broadcasts that received no 7 (`Cls.skip`). Every broadcast of the
loop received one, so a lane's count is zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- **No broadcast of the loop is skipped**: every one received a 7. -/
theorem skip_zero {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (k : Nat) : ((X.tr g).take k).countP (cls .skip) = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he)
  obtain ⟨pc, kd⟩ := e
  by_contra hs
  cases kd <;> try (simp [cls, Mma.skipEv] at hs; done)
  rename_i md a b c recv ok
  simp only [cls, Mma.skipEv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  have := Mma.Export.broadcast_seven hp hX hf words warp get hs.1
  subst this
  have := hs.2
  simp [Mma.low, Ref.Mma.low, Ref.Mma.wordBits, b32, truncBits] at this

end PTX.Kernels.InklingRelDecode.Proof

end
end
