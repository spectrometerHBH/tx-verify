-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.Export.TcForward
public import Kernels.InklingRelDecode.Proof.Common.WorkerCall

/-! ## Common.Export.PairPhase -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem loader_phase (s : Loader.Site) (h : s.pc=2345 ∨ s.pc=2423) :
    Loader.publicationPhase s=1 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_phase (s : Mma.Site) (h : s.pc=2345 ∨ s.pc=2423) :
    Mma.publicationPhase s=1 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- Both count loads precede the first scratch reuse. At the later dispatch
every worker reads the exit byte and reaches neither count load. -/
public theorem pair_phase {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨p,.rd a bs⟩) (site : p=2345 ∨ p=2423) :
    ((X.tr g).take k).countP (Execution.isBarId 1)=1 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change p=_ at pc
  obtain ⟨w,x,r,d,n,rfl⟩ := (pc ▸ state_role s).worker (by omega) (by omega) (by omega)
  have call := worker_called hp hX words (List.getElem?_eq_some_iff.mp he).1.le hs
  rw [publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs]
  cases r with
  | loader round =>
    obtain ⟨_,rfl⟩ := call
    change p=d.site.pc at pc
    change 0+Loader.publicationPhase d.site=1
    rw [Nat.zero_add]
    exact loader_phase _ (pc ▸ site)
  | mma round =>
    obtain ⟨_,rfl⟩ := call
    change p=d.site.pc at pc
    change 0+Mma.publicationPhase d.site=1
    rw [Nat.zero_add]
    exact mma_phase _ (pc ▸ site)

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.BarVisit -/

section

public section

/-! # A lane never visits the optional rendezvous twice in a row

After the optional rendezvous (pc 2326) come the store, its wait and the mandatory rendezvous
(pc 999): the next barrier-0 event of the lane is not at pc 2326. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **Two visits of the optional rendezvous are not at consecutive barrier-0 ordinals.** -/
public theorem no_two_visits (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (nu : NoUbLane X g) {i1 i2 k1 k2}
    (g1 : X.get (g, i1) = some ⟨2326, k1⟩) (g2 : X.get (g, i2) = some ⟨2326, k2⟩)
    (lt : i1 < i2) (cnt : ((X.tr g).take i2).countP (Execution.isBarId 0) =
      ((X.tr g).take i1).countP (Execution.isBarId 0) + 1) : False := by
  have clean (j) (e) (h : X.get (g, j) = some e) : ∀ f, e.kind ≠ .ub f := nu.kind h
  obtain ⟨a1, a2, a3⟩ := after_visit hp hX hf g1 (clean i1 _ g1)
    (fun e h => clean _ e h) (fun e h => clean _ e h) (fun e h => clean _ e h)
  have bz : ∀ j e, X.get (g, j) = some e → (e.pc = 999 ∨ e.pc = 2326) →
      Execution.isBarId 0 e = true := by
    intro j e h pc
    rw [Lib.zero_event hX hp.block h (clean j e h)]
    rcases pc with pc | pc <;> rw [pc] <;> decide +kernel
  have back (a b : Nat) (hab : a ≤ b) (e) (h : X.get (g, b) = some e) :
      ∃ e', X.get (g, a) = some e' := by
    have h' : (X.tr g)[b]? = some e := h
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp h'
    exact ⟨_, List.getElem?_eq_getElem (show a < (X.tr g).length by omega)⟩
  have one : c0 X g (i1 + 1) = c0 X g i1 + 1 := by
    have := c0_succ (X := X) (g := g) (k := i1) (e := ⟨2326, k1⟩) g1
    rw [bz i1 _ g1 (.inr rfl)] at this
    simpa using this
  change c0 X g i2 = c0 X g i1 + 1 at cnt
  rcases Nat.lt_or_ge (i1 + 3) i2 with far | near
  · obtain ⟨e3, g3⟩ := back (i1 + 3) i2 (by omega) _ g2
    have s3 := c0_succ (X := X) (g := g) (k := i1 + 3) (e := e3) g3
    rw [bz _ e3 g3 (.inl (a3 e3 g3))] at s3
    have m1 := c0_mono (X := X) (g := g) (show i1 + 1 ≤ i1 + 3 by omega)
    have m2 := c0_mono (X := X) (g := g) (show i1 + 4 ≤ i2 by omega)
    have m3 : c0 X g (i1 + 4) = c0 X g (i1 + 3 + 1) := rfl
    simp only [ite_true] at s3
    omega
  · have : i2 = i1 + 1 ∨ i2 = i1 + 2 ∨ i2 = i1 + 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd (a1 _ g2) (by simp)
    · exact absurd (a2 _ g2) (by simp)
    · exact absurd (a3 _ g2) (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end
