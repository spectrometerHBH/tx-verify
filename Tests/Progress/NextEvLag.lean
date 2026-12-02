-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Poll
public import Lemmas.V5.Domain.Trace
public import Kernels.TmlFa4Fwd.Proof.Lib.LdKvWait
public import Kernels.TmlFa4Fwd.Proof.Protocol.Block.Channels
import Kernels.TmlFa4Fwd.Proof.Lib.RoundsBound
import Kernels.TmlFa4Fwd.Proof.Mma.Export.CommitLag
import Kernels.TmlFa4Fwd.Proof.Progress.Order
import Kernels.TmlFa4Fwd.Proof.Protocol.Block.Target
import Kernels.TmlFa4Fwd.Proof.Protocol.Block.Winner
import Kernels.TmlFa4Fwd.Proof.Protocol.KV.Handoff
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-! # A channel blocker without the waiter's state: tml-fa4's empty K/V slots

The empty-slot handoff of tml-fa4 gives either an open commit notification or an earlier MMA
lane. The trace-level statement needs the waiter's time and a nonempty trace. The state-level
statement recovers both from the loader state at the end of the trace. -/

namespace PTX.Tests.NextEvLag
open PTX PTX.V5.Domain PTX.Kernels.TmlFa4Fwd PTX.Kernels.TmlFa4Fwd.Proof
open PTX.V5 (okPolls)
open PTX.V5.Progress (Timed Blk threadTime threadTime_of pending_of_noExit)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- Reuse tml-fa4's protocol states and transitions in the V5 time table. -/
def timed (p : Params) (L : Launch) : Timed .inline kernel Assumptions.all L where
  code g :=
    let C := thread p L g
    { D := C.D
      init := C.init
      pc := C.pc
      sub := C.sub
      acc := C.acc
      AtD := C.AtD
      atD_pc := fun h => h.1
      atD_fault := fun h => h.2.2.2.1
      guardOk := fun d gd => ∀ t, C.AtD d t → guardHolds t gd = .ok true
      guardOk_sound := fun h hguard => hguard _ h
      inv := C.inv
      next := C.next }
  time := Progress.time p L

/-- The kernel's scheduling bounds apply to the V5 table because it replays the same trace. -/
private theorem threadTime_eq (p : Params) (L : Launch) (X : Execution) (g : Nat) :
    threadTime (timed p L) X g = PTX.Sched.threadTime (Progress.timed p L) X g := by
  let C := thread p L g
  let D := (timed p L).code g
  have after_eq (events : List Event) (st : Option C.D) :
      D.toMachine.after st events = C.toMachine.after st events := by
    induction events generalizing st with
    | nil => rfl
    | cons e rest ih =>
      change (D.toMachine.next st e).bind _ = (C.toMachine.next st e).bind _
      rw [show D.toMachine.next st e = C.toMachine.next st e from by cases st <;> rfl]
      cases C.toMachine.next st e with
      | none => rfl
      | some st' => exact ih st'
  have state_eq (k : Nat) :
      V5.Frame.stateAt (timed p L).code X g k = PTX.Frame.stateAt (thread p L) X g k :=
    after_eq _ _
  unfold V5.Progress.threadTime PTX.Sched.threadTime
  simp only [state_eq, Progress.timed]
  generalize PTX.Frame.stateAt (thread p L) X g (X.tr g).length = last
  generalize PTX.Frame.stateAt (thread p L) X g ((X.tr g).length - 1) = prev
  rcases last with _ | (_ | _)
  · rcases prev with _ | (_ | _) <;> rfl
  · rfl
  · rfl

/-- A consistent execution extends the lane's trace by the given event. -/
def NextEv (L : Launch) (K : Kernel) (A : List Assumption) (m : Mem0) (X : Execution)
    (g : Nat) (e : Event) : Prop :=
  ∃ Y, Consistent L K A m Y ∧ (Y.tr g).take (X.tr g).length = X.tr g ∧
    Y.get (g, (X.tr g).length) = some e

/-- The channel has a final state, and matching its parity leaves a blocker. -/
def WaitBlk (p : Params) (L : Launch) (X : Execution) (g : Nat) (m : Loc) (q : Nat) : Prop :=
  ∃ f, Final X m f ∧ (f.phase % 2 = q % 2 → Blk (timed p L) X g)

/-- **A blocked wait for empty K/V slot `i % 3` has an earlier blocker**, stated on the trace. -/
theorem kvE_blkN (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow p L X) (hff : ∀ l, ∀ r ∈ X.objects l, r.fault = none) (hub : ¬ HasUb X)
    (hg : g < L.threads) (hne : X.tr g ≠ [])
    (hw : Prologue.warpIndex L g = 14 ∨ Prologue.warpIndex L g = 15) {i : Nat}
    (hi : KvWait p L X g (threadTime (timed p L) X g) i) {f : MBarrier.State}
    (hst : Final X (obj L g (56 + 8 * (i % 3))) f)
    (hpar : f.phase % 2 = (i / 3 + 1) % 2) : Blk (timed p L) X g := by
  obtain ⟨hok, hlate⟩ := hi
  have hmod := Nat.mod_lt i (show 0 < 3 by decide)
  obtain ⟨hph, hcm⟩ := kvE_blocked hp hX hFw hff g hg ⟨i % 3, hmod⟩ ⟨rfl, hw⟩ hst
    (by rw [show okPolls (kvE L g ⟨i % 3, hmod⟩) (X.tr g) = i / 3 from hok, hpar])
  rw [show okPolls (kvE L g ⟨i % 3, hmod⟩) (X.tr g) = i / 3 from hok] at hph
  obtain ⟨R, hR, hi5, htime⟩ := hlate (by omega)
  rcases hcm with h | h
  swap
  · exact .inl ⟨.commit, by simp [V5.Progress.AsyncObl], h⟩
  obtain ⟨z, hzt, hzc, hzw, hwin⟩ := warp_winner hp hX hg (w := 12) (by omega)
  have hRz := hR.cta hzc.symm
  have hcnt : (X.tr z).countP (commitsTo (obj L z (56 + 8 * (i % 3)))) + 1 ≤ i / 3 := by
    rw [obj_cta hzc]
    by_contra hgt
    obtain ⟨e, he, hea⟩ := List.countP_pos_iff.mp
      (show 0 < (X.tr z).countP (commitsTo (obj L g (56 + 8 * (i % 3)))) by omega)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hget : X.get (z, j) = some ((X.tr z)[j]) := List.getElem?_eq_getElem hj
    generalize (X.tr z)[j] = e at hget hea
    obtain ⟨pc, kd⟩ := e
    unfold commitsTo at hea
    split at hea
    · rename_i sp hk
      obtain rfl : kd = .tc (.commit sp) := hk
      obtain ⟨rank, ht⟩ := commit_self hp hX hget
      rw [of_decide_eq_true hea] at ht
      have hz := commitLane_eq hp hX hFw hget ht
      simp only at h
      rw [← hz] at h
      have h' : (X.tr z).countP (commitsTo (obj L g (56 + 8 * (i % 3)))) ≤ f.phase := h
      omega
    · cases hea
  have hbm := mma_rounds_bmax hp hg hR
  have h3 : 3 ≤ i := by omega
  refine .inr ⟨z, pending_of_noExit hX hg hne hzt (by rw [hzc]) (fun k pc hx => ?_), ?_⟩
  · have h1 := mma_exit_commits hp hX hFw hub hzt hzw hwin hRz hx (56 + 8 * (i % 3))
    have h2 := commitAt_kv_total h3 hi5
    omega
  · have hearly := kv_commit_early hp hX hFw hub hzt hzw hwin hRz h3 hi5 hcnt
    rw [← threadTime_eq p L X z] at hearly
    refine hearly.trans_le ?_
    rcases htime with ht | ⟨hi2, ht⟩
    · refine le_trans (le_of_lt (Progress.drain_order p ?_ (by decide))) ht
      omega
    · refine le_trans ?_ ht
      rw [Progress.slotOf_eq (by omega)]
      have : min ((i - 2) / 2) (R + 1) = (i - 2) / 2 := by omega
      rw [this]
      unfold Progress.clk Progress.bandL
      omega

/-- **The channel's export in the consumer's shape**: a lane whose next event is a failed poll of
empty slot `i % 3` with the parity of `i / 3 + 1` is blocked as `WaitBlk` states it, given
the slot's final state and the wait's counts at the lane's time. -/
theorem kvE_waitBlk (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow p L X) (hff : ∀ l, ∀ r ∈ X.objects l, r.fault = none) (hub : ¬ HasUb X)
    (hne : X.tr g ≠ []) (hw : Prologue.warpIndex L g = 14 ∨ Prologue.warpIndex L g = 15)
    {i pc q : Nat} {sc : MbarScope}
    (hN : NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (obj L g (56 + 8 * (i % 3))) q false true sc⟩)
    (hq : q % 2 = (i / 3 + 1) % 2)
    (hi : KvWait p L X g (threadTime (timed p L) X g) i) {f : MBarrier.State}
    (hst : Final X (obj L g (56 + 8 * (i % 3))) f) :
    WaitBlk p L X g (obj L g (56 + 8 * (i % 3))) q := by
  obtain ⟨Y, hY, -, he⟩ := hN
  have hg := V5.Frame.lt_of_get hY he
  exact ⟨f, hst, fun hpar => kvE_blkN hp hX hFw hff hub hg hne hw hi hst (hpar.trans hq)⟩

/-- The state-level statement follows: the lane's time is its state's time. -/
theorem kvE_lag_of_N (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow p L X) (hff : ∀ l, ∀ r ∈ X.objects l, r.fault = none) (hub : ¬ HasUb X)
    (hg : g < L.threads) {b : Bool} {d : Loader.D} {n : Cls → Nat}
    (hσ : V5.Frame.stateAt (timed p L).code X g (X.tr g).length =
      some (some (.inr ⟨.loader b, d⟩, n)))
    (hw : Prologue.warpIndex L g = 14 ∨ Prologue.warpIndex L g = 15) {i : Nat}
    (hi : KvWait p L X g (Progress.time p L g (.inr ⟨.loader b, d⟩, n)) i) {f : MBarrier.State}
    (hst : Final X (obj L g (56 + 8 * (i % 3))) f)
    (hpar : f.phase % 2 = (i / 3 + 1) % 2) : Blk (timed p L) X g := by
  have hne : X.tr g ≠ [] := by
    intro h0
    rw [show (X.tr g).length = 0 by rw [h0]; rfl, V5.Frame.stateAt_zero] at hσ
    have hinit : ((timed p L).code g).init = (.inl (Startup.code p L g).init, fun _ => 0) := rfl
    rw [hinit] at hσ
    cases hσ
  have ht : threadTime (timed p L) X g =
      Progress.time p L g (.inr ⟨.loader b, d⟩, n) :=
    threadTime_of (M := timed p L) hσ
  exact kvE_blkN hp hX hFw hff hub hg hne hw (ht ▸ hi) hst hpar

end
end PTX.Tests.NextEvLag
