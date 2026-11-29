-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Kernel.SharedLifetime
public import Core.Assembly.SharedLifetime

@[expose] public section

/-! # Shared-memory lifetime combinators (`SharedLife`)

Clean `PTX.V5` combinators for discharging `¬ SharedLifetimeUnsafe` both in plain CTA-local
shared kernels (`TmaCopy`, `RowSum`, `BlockSum`) and in multi-role async Blackwell kernels. -/

namespace PTX.V5
open PTX PTX.AsyncCopy

noncomputable section

variable {L : Launch} {K : Kernel} {A : List Assumption} {X : Execution}

/-- **CTA-local shared lifetime**: when every shared use belongs to its issuer's own CTA and
completes before an exit whenever that CTA exits, `SharedLifetimeUnsafe` is impossible. -/
theorem sharedLifetime_of_cta_local
    (hlocal : ∀ e owner, SharedUse L X e owner → owner = e.issuer.1 / L.block)
    (hfin : ∀ e owner, SharedUse L X e owner → CtaExited L X owner →
      SharedFinished L K A X e owner) :
    ¬ SharedLifetimeUnsafe L K A X := by
  rintro ⟨e, owner, hu, ⟨hne, -⟩ | ⟨hx, hnot⟩⟩
  · exact hne (hlocal e owner hu)
  · exact hnot (hfin e owner hu hx)

/-- **CTA-local shared lifetime for thread-only uses**: automatically finishes any non-exit thread
instruction via `SharedFinished.of_thread`, leaving only async uses (if any) to `hasync`. -/
theorem sharedLifetime_of_cta_local_thread
    (hout : ∀ g, L.threads ≤ g → X.tr g = [])
    (hlocal : ∀ e owner, SharedUse L X e owner → owner = e.issuer.1 / L.block)
    (hcases : ∀ e owner, SharedUse L X e owner →
      (∃ i ev, e = .thread i ∧ X.get i = some ev ∧ ∀ pc, ev ≠ ⟨pc, .exit⟩) ∨
      (CtaExited L X owner → SharedFinished L K A X e owner)) :
    ¬ SharedLifetimeUnsafe L K A X :=
  sharedLifetime_of_cta_local hlocal fun e owner hu hx => by
    rcases hcases e owner hu with ⟨i, ev, rfl, he, hne⟩ | hfin
    · exact SharedFinished.of_thread hout he hne (hlocal _ _ hu).symm hx
    · exact hfin hx

/-- **Multi-role / peer-CTA shared lifetime**: discharges `¬ SharedLifetimeUnsafe` from a peer-CTA
startup witness (`PeerSharedStarted`) and an exit-ordering witness (`SharedFinished`). -/
theorem sharedLifetime_of_exit_ordered
    (hstart : ∀ e owner, SharedUse L X e owner → owner ≠ e.issuer.1 / L.block →
      PeerSharedStarted L K A X e owner)
    (hfin : ∀ e owner, SharedUse L X e owner → CtaExited L X owner →
      SharedFinished L K A X e owner) :
    ¬ SharedLifetimeUnsafe L K A X := by
  rintro ⟨e, owner, hu, ⟨hne, hns⟩ | ⟨hx, hnf⟩⟩
  · exact hns (hstart e owner hu hne)
  · exact hnf (hfin e owner hu hx)

/-- Build `SharedFinished` from `CtaExited` and `CompletedBefore` targeting the last event of any
thread `g` in CTA `owner`. -/
theorem sharedFinished_of_exit_dep {e : Ref} {owner g : Nat}
    (hp : X.RefPresent e) (hg : g < L.threads) (hc : g / L.block = owner)
    (hx : CtaExited L X owner)
    (hcb : CompletedBefore L K A X e (.thread (g, (X.tr g).length - 1), false)) :
    SharedFinished L K A X e owner := by
  obtain ⟨pc, hl⟩ := hx g hg hc
  have hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = some ⟨pc, .exit⟩
    rwa [← List.getLast?_eq_getElem?]
  exact ⟨hp, (g, (X.tr g).length - 1), pc, hg, hc, hlast, hcb⟩

/-- Build `SharedFinished` for a performed async stage observed by a wait `w` with a `DepStep` path
to an owner thread `g`'s exit. -/
theorem sharedFinished_of_observed_exit {i w : EvId} {p : Part} {owner g : Nat}
    (hp : X.RefPresent (.async i p)) (hg : g < L.threads) (hc : g / L.block = owner)
    (hx : CtaExited L X owner) (ho : Witness L X (.async i p) w)
    (hdep : Relation.TransGen (DepStep L K X) (.thread w, true)
      (.thread (g, (X.tr g).length - 1), false)) :
    SharedFinished L K A X (.async i p) owner :=
  sharedFinished_of_exit_dep hp hg hc hx (CompletedBefore.of_observed ho hdep)

/-- Build `SharedFinished` for a ref `x` ordered before a wait `w` on mbarrier `m`, where `w` has a
`DepStep` path to an owner thread `g`'s exit. -/
theorem sharedFinished_of_before_exit {m : Loc} {x : Ref} {w : EvId} {owner g : Nat}
    (hp : X.RefPresent x) (hg : g < L.threads) (hc : g / L.block = owner)
    (hx : CtaExited L X owner) (hb : MBarrier.Before (X.objects m) x (.thread w))
    (hdep : Relation.TransGen (DepStep L K X) (.thread w, true)
      (.thread (g, (X.tr g).length - 1), false)) :
    SharedFinished L K A X x owner :=
  sharedFinished_of_exit_dep hp hg hc hx (CompletedBefore.of_before hb hdep)

end
end PTX.V5
