-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
public import Lemmas.V5.Progress.Poll
public import Kernels.TmlFa4Fwd.Assumptions.WellFormed
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoad
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Progress.Async
import Kernels.TmlFa4Fwd.Proof.Progress.Bar
import Lemmas.V5.Cert.StaticSafe
import Tactics.KernelRfl

public section

/-! # Progress at an mbarrier poll: the lag contract and the shortfall

The V5 port of `Lemmas.Kernel.Progress.{Handoff,HandoffBlockers}` for this kernel. A released
poller `g` of object `b` whose next event polls `b` (`PollsOn`) steps (`steps_of_short`) when,
should the object's final phase have the poll's parity, the poll is short (`Protocol.Short`: an
open asynchronous obligation, or a producer of `g`'s CTA short of the waited use, `shortfall` of
`Protocol/Rings*.lean`). The lag contract `Iface.MbarLag` makes such a producer a blocker
(`blk_of_short`): it has not exited (`exit`, `bound`) and it is earlier than the waiter (`early`,
`wait`). The blocker survives the failed poll's extension (`V5.Progress.mbarAt_of`), and the
poller's time is at least 2 (`MbarLag.two`), so `V5.Progress.mbar_at_steps` steps it. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface Protocol

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {M : Iface.Timed L}
  {b : Mb} {τ : Nat → Nat → Nat} {total : Nat → Nat}

/-- The successful polls of `b` over the thread's whole trace. -/
theorem polls_length (g : Nat) :
    polls L X g (X.tr g).length b = okPolls (b.loc L (cta L g)) (X.tr g) := by
  simp [polls, pre]

/-- Threads of one CTA are of one cluster. -/
theorem cluster_of_cta {y g : Nat} (h : cta L y = cta L g) :
    L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block) := by
  simp only [cta] at h
  rw [h]

/-- **A short poll has a blocker**, under the lag contract of `b`: the short producer has not
exited, and it is earlier than the poller. -/
theorem blk_of_short (H : MbarLag L M X b τ total)
    (hX : Consistent L kernel Assumptions.all m X) (hub : ¬ HasUb X) {g : Nat}
    (hg : g < L.threads) (hb : b.Poller L g) (hpd : Frame.Pending L X g)
    (hpo : PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset)
    (hne : X.tr g ≠ []) (hs : Short L X g b) : Blk M X g := by
  rcases hs with ⟨o, ho, hobl⟩ | ⟨y, hy, hcy, hpy, hlt⟩
  · exact .inl ⟨o, ho, hobl⟩
  have h2 := H.bound hub hg hb hpd hpo
  have hnx : ∀ j pc, X.get (y, j) ≠ some ⟨pc, .exit⟩ := by
    intro j pc hj
    have h1 := H.exit hy hpy hj
    rw [hcy] at h1
    omega
  refine .inr ⟨y, pending_of_noExit hX hg hne hy (cluster_of_cta hcy) hnx, ?_⟩
  have := H.early hy hpy hlt (by rw [hcy]; exact h2) hnx
  rw [hcy] at this
  exact Nat.lt_of_lt_of_le this (H.wait hub hg hb hpd hpo)

/-- **A released poller whose poll would be short steps**, under the lag contract of `b`: the
poll is blocked (`pollBlocked_of`), an `MbarAt` one below the poller's time (`mbarAt_of`), and
the poller is at time at least 2. -/
theorem steps_of_short (H : MbarLag L M X b τ total) (hmax : Maximal L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hb : b.Poller L g) (hpd : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ [])
    (hpo : PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset)
    {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before)
    (hsf : before.phase % 2 = (polls L X g (X.tr g).length b + b.pollOffset) % 2 →
      Short L X g b) :
    Steps M m X (.thread g) := by
  have hX := hmax.1
  have hg := hpd.1
  have h2 : 2 ≤ threadTime M X g :=
    le_trans (H.two _) (le_trans (H.mono _ (Nat.zero_le _)) (H.wait hub hg hb hpd hpo))
  refine mbar_at_steps Assumptions.wfStep hub hmax hpd hrel hne
    (mbarAt_of (pollBlocked_of hpo hst fun hpar => ?_)) (by omega) h2
  rw [← polls_length] at hpar
  exact blk_of_short H hX hub hg hb hpd hpo hne (hsf hpar)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress

/-! # Progress at the mbarrier polls of every object

`shortfall_all`: every object's failed poll of a phase with the poll's parity is short
(`Protocol/Rings*.lean`, one family each). `mbar_steps` (design section 3e): a released poller
whose next event polls one of its objects steps, from the object's lag contract
(`Iface.TimeFacts.mbar`) and `Progress.steps_of_short`. The polled object has a state because the
poller has passed its barrier 0 (`Protocol.state_exists`).

The rings' premises beyond `ThreadFacts` are `RingsTmem.SpinAll` (`Iface.AsyncFacts.spin`) and
`LoadExtra`, whose fields are `ThreadFacts` fields (`Protocol.loadExtra`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface Protocol Protocol.RingsTmem

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every object's shortfall.** -/
theorem shortfall_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hspin : SpinAll X) (hLE : LoadExtra L X) :
    ∀ b, ShortfallOf L X b
  | .qFull st => shortfall_qFull hp hX ht hLE hspin st
  | .qEmpty st => shortfall_qEmpty hp hX ht hLE hspin st
  | .kvFull j => shortfall_kvFull hp hX ht hLE hspin j
  | .kvEmpty j => shortfall_kvEmpty hp hX ht hLE hspin j
  | .sFull st => shortfall_sFull hp hX ht hspin st
  | .pFull st => shortfall_pFull hp hX ht hspin st
  | .p2Full st => shortfall_p2Full hp hX ht hspin st
  | .oFull st => shortfall_oFull hp hX ht st
  | .credit st => shortfall_credit hp hX ht hspin st
  | .ready st => shortfall_ready hp hX ht st
  | .free st => shortfall_free hp hX ht st
  | .biasFull st => shortfall_biasFull hp hX ht hLE hspin st
  | .biasEmpty st => shortfall_biasEmpty hp hX ht hLE hspin st
  | .unused k => shortfall_unused k

/-- **A released poller of one of its objects steps** (design section 3e), when it has passed
its barrier 0 (change request CR-7.9 on `Iface.ThreadNext`). -/
theorem mbar_steps (hp : Pre p L m) {T : TileMap} (hc : Iface.Contract p L m T)
    {M : Iface.Timed L}
    (hM : ∀ X, Consistent L kernel Assumptions.all m X → Iface.TimeFacts L M X)
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    {g : Nat} (hpd : Frame.Pending L X g) {b : Mb} (hb : b.Poller L g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ [])
    (hpoll : PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset)
    (hb0 : ∃ j pc cnt, At X g j ⟨pc, .bar barStart cnt .sync⟩ ∧ j + 1 < (X.tr g).length) :
    V5.Progress.Steps M m X (.thread g) := by
  have hX := hmax.1
  have ht := hc.facts X hX
  have hub := safe_noUb (hs.2 X hX)
  have hLE := loadExtra ht
  obtain ⟨τ, total, H⟩ := (hM X hX).mbar b
  obtain ⟨j, pc, cnt, hj, hjl⟩ := hb0
  obtain ⟨before, hst, -⟩ := state_exists hp hX ht hpd.1 hj (Nat.lt_succ_self j) hjl b
  exact steps_of_short H hmax hub hb hpd hrel hne hpoll hst fun hpar =>
    shortfall_all hp hX ht (hc.async X hX).spin hLE b hpd.1 hb hst hpar

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface AsyncCopy

variable {p : Params} {L : Launch} {m : Mem0}

private theorem sizedWrites :
    kernel.code.all (fun ins => PTX.V5.Cert.Scan.sizedWrite ins.op) = true := by
  kernel_rfl

/-- Each operand byte of an MMA that has yet to read its operands has a visible write. -/
@[expose] def OperandSources (L : Launch) (X : Execution) : Prop :=
  ∀ {i d s acc mask}, X.MmaIssue i d s acc mask → X.async.mmaOperands i = none →
    ∀ {isB idx l}, X.MmaFootprint i isB idx l →
      ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
        ByteCausality L X l w (.async i (.mmaRead isB idx))

/-- The issue facts fix the issuer and descriptor, while every write defines its covered bytes. -/
private theorem operandVisible {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (ha : AsyncFacts L m X) (hw : WrLen X) (hs : OperandSources L X) :
    OperandVisible L X := by
  refine ⟨?_, fun i d s acc mask hi hn => ?_⟩
  · rintro i j ⟨d, s, acc, mask, hi⟩ ⟨d', s', acc', mask', hj⟩ hwarp
    exact ht.mma.tc_one ⟨d, s, acc, mask, hi⟩ (.inl ⟨d', s', acc', mask', hj⟩) hwarp.1.2.2
  · obtain ⟨c, hspec⟩ := Protocol.spec128_of hX ht hi
    have hvalid : TcMma.Valid s.descriptor := by
      rcases hspec.dsc with h | h <;> rw [h]
      · exact Tm.qkDsc_valid
      · exact Tm.pvDsc_valid
    exact ⟨hvalid, fun _ _ _ hf =>
      ⟨hs hi hn hf, fun _ _ _ hmw hc _ => wbyte_of_write hX ht ha hw hmw hc⟩⟩

/-- The thread classification and the asynchronous steppers discharge every obligation of a
maximal execution under the contract's time table, given visibility of the MMA operands. -/
theorem progress_of_contract (hp : Pre p L m) {T : TileMap} (hc : Contract p L m T)
    (ha : ∀ X, Consistent L kernel Assumptions.all m X → OperandSources L X)
    (hs : SafeGoal kernel Assumptions.all L m) : ProgressGoal kernel Assumptions.all L m := by
  obtain ⟨M, -, htime, hnext⟩ := hc.progress
  apply progress_of_thread_steps M
  · intro X g hmax hpd
    rcases hnext hs X g hmax hpd with h | ⟨b, hb, hr, hne, hpo, hstart⟩ |
      ⟨id, cnt, pc, hr, hlen, hlast⟩
    · exact h
    · exact mbar_steps hp hc htime hs hmax hpd hb hr hne hpo hstart
    · exact bar_steps hp hc htime hs hmax hpd hr hlen hlast
  · intro X o hmax hobl hn
    have hX := hmax.1
    have hw : WrLen X := Cert.write_length_of_scan hX sizedWrites
    have hov := operandVisible hX (hc.facts X hX) (hc.async X hX) hw (ha X hX)
    exact async_steps hp hc hs hmax ⟨hov, hw⟩ hobl hn

end PTX.Kernels.TmlFa4Fwd.Proof.Progress
