-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Progress.Descent
public import Kernels.TmlFa4Fwd.Proof.Ref.Agree

public section

/-! # A next poll of tml-fa4's empty K/V slot has a blocker

When the final phase matches the next poll's parity, the K/V ring gives an open asynchronous
obligation or an MMA producer short of the waited use. Its lag under the V5 time table makes
the producer a pending, earlier thread. -/

namespace PTX.Tests.NextEvLag
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd PTX.Kernels.TmlFa4Fwd.Proof Iface
open TraceSched

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {j : Fin 3}
  {S : CollSched L} {before : MBarrier.State}

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : ThreadFacts L X) (hspin : Protocol.RingsTmem.SpinAll X)
  (htrack : Frame.Tracked (Thread.ctl p L) X) (hS : TraceScanMma.MmaSched p L S)
  (hrb : ∀ y < L.threads, ∀ k, RecvBefore L X S y k)
  (hLd : Agree.LdScanPrem p L X) (hLd' : Agree.LdScanPrem2 p L X) (hub : ¬ HasUb X)
  (hpd : Frame.Pending L X g) (hb : (Mb.kvEmpty j).Poller L g)
  (hpo : PollsOn kernel Assumptions.all L X g ((Mb.kvEmpty j).loc L (cta L g)) 1)
  (hst : MBarrier.stateBefore (X.objects ((Mb.kvEmpty j).loc L (cta L g)))
    (X.objects ((Mb.kvEmpty j).loc L (cta L g))).length = some before)

include hp hX ht hspin htrack hS hrb hLd hLd' hub hpd hb hpo hst in
/-- A matching final phase leaves an asynchronous obligation or an earlier pending thread. -/
theorem kvE_blkN (hne : X.tr g ≠ [])
    (hpar : before.phase % 2 =
      (okPolls ((Mb.kvEmpty j).loc L (cta L g)) (X.tr g) + 1) % 2) :
    Blk (Time.timed p L) X g := by
  obtain ⟨τ, total, hlag⟩ := Agree.lag_kvEmpty hp hX htrack hS hrb hLd hLd' j
  have hshort := Protocol.shortfall_kvEmpty hp hX ht (Protocol.loadExtra ht) hspin j hpd.1 hb hst
    (by simpa [Progress.polls_length, Mb.pollOffset] using hpar)
  exact Progress.blk_of_short hlag hX hub hpd.1 hb hpd hpo hne hshort

include hp hX ht hspin htrack hS hrb hLd hLd' hub hpd hb hpo hst in
/-- The next acquire poll of the empty slot has a blocker when its final phase is not ready. -/
theorem kvE_waitBlk (hne : X.tr g ≠ []) : PollBlocked (Time.timed p L) X g :=
  pollBlocked_of hpo hst (kvE_blkN hp hX ht hspin htrack hS hrb hLd hLd' hub hpd hb hpo hst hne)

include hp hX ht hspin htrack hS hrb hLd hLd' hub hpd hb hpo hst in
/-- A final loader state witnesses a nonempty trace and gives the waiter's time. -/
theorem kvE_lag_of_N {b : Bool} {d : Loader.D} {n : Time.Ghost}
    (hσ : Frame.stateAt (Time.tm p L) X g (X.tr g).length =
      some (some (.inr ⟨.loader b, d⟩, n)))
    (hpar : before.phase % 2 =
      (okPolls ((Mb.kvEmpty j).loc L (cta L g)) (X.tr g) + 1) % 2) :
    (∃ o, AsyncObl o ∧ PTX.Descent.Obl L X o) ∨
      ∃ y, Frame.Pending L X y ∧ threadTime (Time.timed p L) X y < Time.Ld.time p d n := by
  have hne : X.tr g ≠ [] := by
    intro hz
    have hlen : (X.tr g).length = 0 := by rw [hz]; rfl
    rw [hlen, Frame.stateAt_zero] at hσ
    have hinit : (Time.tm p L g).init = (.inl (Startup.code p L g).init, fun _ => 0) := rfl
    rw [hinit] at hσ
    cases hσ
  rcases kvE_blkN hp hX ht hspin htrack hS hrb hLd hLd' hub hpd hb hpo hst hne hpar with
    ho | ⟨y, hy, hlt⟩
  · exact .inl ho
  · have ht' : threadTime (Time.timed p L) X g = Time.Ld.time p d n :=
      threadTime_of (M := Time.timed p L) hσ
    exact .inr ⟨y, hy, hlt.trans_eq ht'⟩

end
end PTX.Tests.NextEvLag
