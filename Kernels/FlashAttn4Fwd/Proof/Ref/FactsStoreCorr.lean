-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsPollColl
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Support

public section

-- ===== from FactsStore =====
/-! # The store warp's polls and arrivals

The store warp's part of `OutputFacts.staged_poll` and `OutputFacts.free_arrive` (the role
cases `Facts.Store.staged_poll`, `Facts.Store.free_arrive`, for a thread of warp 13), from its
run invariant (`Store.Counts`):

* an event of a thread of warp 13 that the prologue does not fire is fired at a store state with
  the role's counts and has the state's shape (`Facts.store_ev`, `Store.Ev`);
* a poll fires at a wait site, on its stage's staged barrier of the thread's CTA, with the parity
  of the item index, which is that of the thread's earlier successful polls of the barrier
  (`Counts.staged`); it acquires;
* an arrival fires at a free site, on its stage's free barrier of the thread's CTA, one release
  arrival without transaction bytes, after one more successful poll of the stage's staged
  barrier than its earlier free arrivals of the stage (`Counts.staged`, `Counts.freed`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A store-warp event**: an event of a thread of warp 13 that the prologue does not fire comes
from a store state with the role's counts and invariant, and has the state's shape. -/
theorem Facts.store_ev (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (hw : warpOf L g = 13) (he : X.get (g, k) = some e) (hpk : ¬ Prologue.ProKind e.kind)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d, V5.Frame.stateAt (code L) X g k = some (some (.inr (.store d))) ∧
      Store.Counts L g d ((X.tr g).take k) ∧ (d.site = .setMaxReg ∨ Store.Inv L g d) ∧
      Store.EvT P L g d e ∧ e.pc = d.site.pc := by
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he hub
  rcases d with p | r
  · refine absurd (pro_event hpre hX he hσ fun f h => hub e.pc f ?_).proKind hpk
    obtain ⟨pc, k⟩ := e
    simp only at h
    subst h
    rfl
  · have hw' := role_warp_run hpre hg
      (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k r hσ
    cases r with
    | store d => exact ⟨d, hσ, hJ, hi, Store.shapeT hpre hg hat hi hc hf, fires_pc hf⟩
    | _ => simp [Role.kind, RoleKind.Warp, hw] at hw'

/-- A store-warp event of a kind the prologue does not fire. -/
theorem Facts.store_ev' (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {kd : Kind} (hg : g < L.threads)
    (hw : warpOf L g = 13) (he : X.get (g, k) = some ⟨pc, kd⟩) (hpk : ¬ Prologue.ProKind kd)
    (hub : ∀ f, kd ≠ .ub f) :
    ∃ d, V5.Frame.stateAt (code L) X g k = some (some (.inr (.store d))) ∧
      Store.Counts L g d ((X.tr g).take k) ∧ (d.site = .setMaxReg ∨ Store.Inv L g d) ∧
      Store.EvT P L g d ⟨pc, kd⟩ ∧ pc = d.site.pc :=
  Facts.store_ev hpre hX ht hg hw he hpk fun _ f h => hub f (Event.mk.inj h).2

/-- The stage barriers of the store warp's counts are the interface's. -/
theorem Store.stagedAt_eq (L : Launch) (g st : Nat) :
    Store.stagedAt L g st = stagedBar L (ctaOf L g) st := by
  simp only [Store.stagedAt, stagedBar, ctaOf, Nat.add_assoc]

theorem Store.freeAt_eq (L : Launch) (g st : Nat) :
    Store.freeAt L g st = freeBar L (ctaOf L g) st := by
  simp only [Store.freeAt, freeBar, ctaOf, Nat.add_assoc]

/-- The positions of the arrivals. -/
theorem kernel_arrive_pcs : OpPcsFast kernel.code arriveOp Ref.Sites.mbarArrive.toList = true := by
  decide +kernel

/-- A store state's poll is of its stage's staged barrier, with the parity of its item index. -/
theorem Store.ev_wait {P : Params} {L : Launch} {g : Nat} {d : Store.D} {pc : Nat} {m : Loc}
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hev : Store.EvT P L g d ⟨pc, .wait m p ok acq sc⟩) :
    ∃ st, d.site = .wait st ∧ m = Store.stagedAt L g st ∧ p = d.i % 2 ∧ acq = true ∧
      sc = .cta := by
  obtain ⟨site, i⟩ := d
  cases site <;> simp only [Store.EvT, Store.Ev, reduceCtorEq, exists_false] at hev
  case wait st =>
    obtain ⟨_, hk⟩ := hev
    simp only [Kind.wait.injEq] at hk
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hk
    exact ⟨st, rfl, rfl, rfl, rfl, rfl⟩

/-- A store state's arrival is one release unit without bytes on its stage's free barrier. -/
theorem Store.ev_arrive {P : Params} {L : Launch} {g : Nat} {d : Store.D} {pc : Nat} {m : Loc}
    {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hev : Store.EvT P L g d ⟨pc, .arrive m tx c rel sc⟩) :
    ∃ st, d.site = .free st ∧ m = Store.freeAt L g st ∧ tx = 0 ∧ c = 1 ∧ rel = true ∧
      sc = .cta := by
  obtain ⟨site, i⟩ := d
  cases site <;> simp only [Store.EvT, Store.Ev, reduceCtorEq, exists_false] at hev
  case free st =>
    simp only [Kind.arrive.injEq] at hev
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hev
    exact ⟨st, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Store.stagedAt_inj {L : Launch} {g c st : Nat} {st0 : Fin 2}
    (h : stagedBar L c st = Store.stagedAt L g st0) : c = ctaOf L g ∧ st = st0.val := by
  rw [Store.stagedAt_eq] at h
  simp only [stagedBar, Loc.mk.injEq, true_and] at h
  exact ⟨h.1, by omega⟩

theorem Store.freeAt_inj {L : Launch} {g c st : Nat} {st0 : Fin 2}
    (h : freeBar L c st = Store.freeAt L g st0) : c = ctaOf L g ∧ st = st0.val := by
  rw [Store.freeAt_eq] at h
  simp only [freeBar, Loc.mk.injEq, true_and] at h
  exact ⟨h.1, by omega⟩

/-- **The store warp's polls of a staged barrier** (`OutputFacts.staged_poll`, for a thread of
warp 13): of its CTA's barrier, with the parity of its earlier successful polls of it; a poll
acquires. -/
theorem Facts.Store.staged_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g = 13 → st < 2 → X.get (g, i) = some ⟨pc, .wait (stagedBar L c st) p ok acq sc⟩ →
        warpOf L g = 13 ∧ c = ctaOf L g ∧
        p % 2 = okPolls (stagedBar L c st) ((X.tr g).take i) % 2 ∧ (ok = true → acq = true) := by
  intro g i pc p c st ok acq sc hg hw hst he
  obtain ⟨⟨site, n⟩, -, hJ, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
  obtain ⟨st0, rfl, hm, rfl, rfl, -⟩ := Store.ev_wait hev
  obtain ⟨rfl, rfl⟩ := Store.stagedAt_inj hm
  refine ⟨hw, rfl, ?_, fun _ => rfl⟩
  rw [hm, hJ.staged st0]
  simp [Store.done, Store.before]

/-- **The store warp's arrivals on a free barrier** (`OutputFacts.free_arrive`, for a thread of
warp 13): one release arrival without transaction bytes on its CTA's barrier, after one more
successful poll of the stage's staged barrier than its earlier free arrivals of the stage. -/
theorem Facts.Store.free_arrive (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g = 13 → st < 2 →
      X.get (g, i) = some ⟨pc, .arrive (freeBar L c st) tx cnt rel sc⟩ →
        warpOf L g = 13 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
        arrivals (freeBar L c st) ((X.tr g).take i) + 1 ≤
          okPolls (stagedBar L c st) ((X.tr g).take i) := by
  intro g i pc tx cnt c st rel sc hg hw hst he
  obtain ⟨⟨site, n⟩, -, hJ, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
  obtain ⟨st0, rfl, hm, rfl, rfl, rfl, -⟩ := Store.ev_arrive hev
  obtain ⟨rfl, rfl⟩ := Store.freeAt_inj hm
  refine ⟨hw, rfl, rfl, rfl, rfl, ?_⟩
  rw [hm, ← Store.stagedAt_eq, hJ.staged st0, hJ.freed st0]
  rcases Store.fin2_cases st0 with rfl | rfl <;> simp [Store.done, Store.before, Store.Site.pos]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsStoreCross =====
/-! # The store warp's parts of the cross-warp premises

* `Cross.NoRegReentry_store`: the store warp's successor is never its `setmaxnreg` site.
* `Cross.pollAgree_store`: two lanes of the store warp polling at one position in one round poll
  one object with one parity. A store lane's polls at `wait st` are exactly its polls of stage
  `st`'s staged barrier (`store_round_eq`), one per earlier item (`Store.Counts.staged`), so the
  round is the item, whose parity the poll carries (`Store.Ev`).
* `Cross.PollRest_store`: the store warp needs no order between its lanes' polls. Its polls are
  at the two staged waits, each of one staged barrier per CTA (`store_poll_state`), and the
  branches after them are exempt for polls of one mbarrier (`Assumptions.pollAgree`,
  ASM-POLL-AGREE; `store_wait_pollAgree`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The store warp's successor is never its `setmaxnreg` site. -/
theorem Store.next_not_setMaxReg {g : Nat} {d d' : Store.D} {e : Event}
    (hn : Store.next L g d e = some (some d')) : d'.site ≠ .setMaxReg := by
  obtain ⟨site, i⟩ := d
  cases site <;> simp only [Store.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try unfold Store.itemEnd)
  all_goals (try split_ifs)
  all_goals simp

/-- **`Cross.NoRegReentry`, store part.** -/
theorem Cross.NoRegReentry_store {g : Nat} {d : Store.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.store d)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  obtain ⟨r'', hr, hk⟩ := code_next_inr h
  cases hr
  cases r' with
  | store d' =>
    have hn := next_role (fun _ _ h => Role.store.inj h) h
    have hs := Store.next_not_setMaxReg hn
    obtain ⟨site', i'⟩ := d'
    simp only at hs
    cases site' <;> simp_all [nextKind, storeKind]
  | _ => simp [Role.kind] at hk

/-- A store lane's polls at `wait st` are its polls of stage `st`'s staged barrier. -/
theorem store_round_eq (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} (hg : g < L.threads) (hw : warpOf L g = 13)
    (st : Fin 2) :
    pollRound (Store.Site.wait st).pc ((X.tr g).take k) =
      okPolls (Store.stagedAt L g st) ((X.tr g).take k) := by
  unfold pollRound okPolls
  apply List.countP_congr
  intro x hx
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨xpc, xk⟩ := x
  cases xk
  case wait m' p' ok' acq' sc' =>
    cases ok'
    · simp [okPollAt, okPoll, sourceWaitSuccess]
    · obtain ⟨d, -, -, -, hev, hpc⟩ := Facts.store_ev' hpre hX ht hg hw hj id nofun
      obtain ⟨st0, hs, rfl, -⟩ := Store.ev_wait hev
      rw [hs] at hpc
      subst hpc
      simp only [okPollAt, okPoll, sourceWaitSuccess, beq_iff_eq, decide_eq_true_eq]
      rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases st0 with rfl | rfl <;>
        simp [Store.stagedAt, Store.Site.pc]
  all_goals simp [okPollAt, okPoll, sourceWaitSuccess]

/-- A store lane's poll is at the wait of a stage `st`, of stage `st`'s staged barrier, with the
parity of the item `i`, which is the number of its earlier successful polls of that barrier. -/
theorem store_poll_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {y j pcy py : Nat} {my : Loc} {oky acqy : Bool}
    {scy : MbarScope} (hy : y < L.threads) (hwy : warpOf L y = 13)
    (hey : X.get (y, j) = some ⟨pcy, .wait my py oky acqy scy⟩) :
    ∃ st : Fin 2, ∃ i, pcy = (Store.Site.wait st).pc ∧ my = Store.stagedAt L y st ∧
      py = i % 2 ∧ okPolls (Store.stagedAt L y st) ((X.tr y).take j) = i := by
  obtain ⟨⟨site, i⟩, -, hJ, -, hev, hpc⟩ := Facts.store_ev' hpre hX ht hy hwy hey id nofun
  obtain ⟨st0, rfl, rfl, rfl, -⟩ := Store.ev_wait hev
  refine ⟨st0, i, hpc, rfl, rfl, ?_⟩
  rw [hJ.staged st0]
  simp [Store.done, Store.before]

/-- The branches after the store warp's waits are selected by `Assumptions.pollAgree`. -/
theorem store_wait_pollAgree (st : Fin 2) :
    Assumptions.all.any (·.uniPoll ((Store.Site.wait st).pc + 1)) = true := by
  revert st
  decide

/-- **`PollRest`, store part**: two lanes of the store warp polling at one position poll one
object, at a branch exempt for polls of one mbarrier, so the premise of `PollRest` that asks for
an order fails. -/
theorem Cross.PollRest_store (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g h k k' pc p p' : Nat} {m m' : Loc}
    {ok ok' acq acq' : Bool} {sc sc' : MbarScope} (hw : warpOf L g = 13)
    (hsw : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩) :
    ¬ (m ≠ m' ∨ Assumptions.all.any (·.uniPoll (pc + 1)) = false) := by
  obtain ⟨⟨hg, hh, hcta⟩, hwarp⟩ := hsw
  have hwh : warpOf L h = 13 := by simp only [warpOf] at hw ⊢; omega
  obtain ⟨st, -, hpc, rfl, -⟩ := store_poll_state hpre hX ht hg hw he
  obtain ⟨st', -, hpc', rfl, -⟩ := store_poll_state hpre hX ht hh hwh he'
  have hst : st = st' := by
    rw [hpc] at hpc'
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases st' with rfl | rfl <;>
      first | rfl | (exfalso; revert hpc'; decide)
  subst hst
  rintro (hm | hs)
  · exact hm (by simp only [Store.stagedAt, hcta])
  · rw [hpc, store_wait_pollAgree] at hs
    cases hs

/-- **`PollAgree`, store part**: two lanes of the store warp polling at one position in one
round poll one object with one parity. -/
theorem Cross.pollAgree_store (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g h k k' pc p p' : Nat} {m m' : Loc}
    {ok ok' acq acq' : Bool} {sc sc' : MbarScope} (hw : warpOf L g = 13)
    (hsw : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k')) :
    m = m' ∧ p % 2 = p' % 2 := by
  obtain ⟨⟨hg, hh, hcta⟩, hwarp⟩ := hsw
  have hwh : warpOf L h = 13 := by simp only [warpOf] at hw ⊢; omega
  have hctah : h / L.block = g / L.block := hcta.symm
  obtain ⟨st, i, hpc, rfl, rfl, hc1⟩ := store_poll_state hpre hX ht hg hw he
  obtain ⟨st', i', hpc', rfl, rfl, hc2⟩ := store_poll_state hpre hX ht hh hwh he'
  have hst : st = st' := by
    rw [hpc] at hpc'
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases st' with rfl | rfl <;>
      first | rfl | (exfalso; revert hpc'; decide)
  subst hst
  rw [hpc, store_round_eq hpre hX ht hg hw, hc1] at hr
  rw [store_round_eq hpre hX ht hh hwh, hc2] at hr
  subst hr
  refine ⟨?_, rfl⟩
  simp only [Store.stagedAt, hctah]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsWarpRoles =====
/-! # The poll fields of `WarpSyncFacts` with the MMA and loader warps' parts plugged in

The rendezvous collectives are the MMA and loader warps' (`Cross.pollColl`), so `poll_order`
needs only the other positions' order (`PollRest`); the store warp's polls are exempt
(`Cross.PollRest_store`, `Assumptions.pollAgree`), so only the other warps' part remains
(`PollRestRest`: softmax WP5, correction WP6). Lane agreement at the polls holds for warps
12 and 14 (`Cross.PollAgree_mma`, `Cross.PollAgree_loader`); the other warps' part is
`PollAgreeRest` (softmax WP5, correction WP6, store WP1). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- `PollRest` for the warps other than the store warp. -/
@[expose] def PollRestRest (L : Launch) (X : Execution) : Prop :=
  ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', warpOf L g ≠ 13 → g < L.threads →
    h < L.threads → g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → V5.pollBranch kernel (pc + 1) = true →
    rdvPos (pc + 1) = false →
    (m ≠ m' ∨ Assumptions.all.any (·.uniPoll (pc + 1)) = false) →
    pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
    PollBefore L kernel X (g, k) (h, k')

/-- `PollRest` from the other warps' part: the store warp's polls are exempt. -/
theorem pollRest_of_rest (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hrest : PollRestRest L X) : PollRest L X := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hb hu hd hlt
  by_cases h13 : warpOf L g = 13
  · exact absurd hd (Cross.PollRest_store hpre hX ht h13 hw he he')
  · exact hrest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h13 hg hh hgh hw he he' hb hu hd hlt

/-- `PollAgree` for the warps other than 12 and 14 (softmax, correction, store; the idle warp
has no poll). -/
@[expose] def PollAgreeRest (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool} {sc sc' : MbarScope}
    {d d' : ThreadD}, warpOf L g ≠ 12 → warpOf L g ≠ 14 → SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
    pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k') → m = m' ∧ p % 2 = p' % 2

/-- `PollAgree` from the MMA and loader warps' parts and the others'. -/
theorem pollAgree_of_rest (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hrest : PollAgreeRest L X) : PollAgree L X := by
  intro g h k k' pc p p' m m' ok ok' acq acq' sc sc' d d' hw hσ hσ' he he' hr
  by_cases h12 : warpOf L g = 12
  · exact Cross.PollAgree_mma hpre hX ht hw h12 hσ hσ' he he' hr
  by_cases h14 : warpOf L g = 14
  · exact Cross.PollAgree_loader hpre hX ht h14 hw hσ hσ' he he' hr
  exact hrest h12 h14 hw hσ hσ' he he' hr

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsCorrSync =====
/-! # The correction warps' statistics barriers and credits

An event of a thread of warps 8 to 11 is fired from a prologue state (of a prologue kind) or
from a correction state, with the role's run invariant (`Correction.Counts`), its state
invariant and its site's event (`corr_origin`). From the site events: the thread's
named-barrier events are the start and end barriers (`bar 2, 416`) and the syncs of its two
statistics barriers (`k + 3`, `k + 7` with `k = w - 8`, count 64), so its count of events on a
statistics barrier is its count of syncs there (`barOrd_corr`). The credit arrivals and the
loads of the statistics words follow one more sync of the stage than credits of the stage
(`Counts.sync`, `Counts.credit` at the sites `credit a`, `ldA st`, `ldL st`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A correction warp's index in the group is its warp less 8. -/
theorem corr_kOf {g : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) :
    Correction.kOf L g = warpOf L g - 8 := by
  simp only [Correction.kOf, Correction.tidOf, warpOf] at *
  omega

/-- **The origin of a correction thread's event**: a prologue event, or the site event of a
correction state with the role's run invariant. -/
theorem corr_origin (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    (∃ p, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) ∧ Prologue.ProKind e.kind) ∨
    ∃ (d : Correction.D) (t : TState) (ins : Instr) (o : Option TState),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take k) ∧ Correction.Inv L g d ∧
      Correction.AtD L g d t ∧
      kernel.code[d.site.pc]? = some ins ∧ Fires d.site.pc (eventTmpl asms L g t ins.op) e o ∧
      (e.kind ≠ .exit → Correction.Ev L g d e) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he hub
  rcases d with p | r
  · refine .inl ⟨p, hσ, ?_⟩
    exact (pro_event hpre hX he hσ (fun f h => hub e.pc f (by rw [← h]))).proKind
  · have hrw := role_warp_run hpre hg
      (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg)
      k r hσ
    cases r with
    | corr d =>
      exact .inr ⟨d, t, ins, o, hσ, hJ, hi, hat, hc, hf,
        fun _ => Correction.site_event hpre hg (d := d) hat hi hc hf⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hrw; omega

/-- Item `i` exists exactly when its index is below the item count. -/
theorem Correction.lt_items_iff (hpre : Pre P L mem0) {g i : Nat} :
    i < Correction.items L g ↔ Correction.work L g i < totOf L := by
  rw [Work.totOf_eq' hpre]
  exact Work.lt_T_iff hpre

/-- The role's trips are at least one. -/
theorem corr_trips_pos (hpre : Pre P L mem0) : 1 ≤ Correction.trips L := by
  have := skOf_eq hpre; have := hpre.skPos
  unfold Correction.trips; omega

/-- The stage of a credit arrival is the stage of its barrier. -/
theorem corr_credit_site {g : Nat} {a : Fin 6} {st : Nat}
    (h : Correction.ownLoc L g (240 + 8 * (a.val % 2)) = statsBar L (ctaOf L g) st) :
    a.val % 2 = st := by
  simp only [Correction.ownLoc, statsBar, Correction.sb, Loc.mk.injEq] at h
  omega

/-- The correction's remote arrivals and its O-full polls are sites of the cluster-scope
assumption. -/
theorem corr_clusterSites :
    (Correction.Site.free 0).pc ∈ Assumptions.clusterMbarSites ∧
    (Correction.Site.free 1).pc ∈ Assumptions.clusterMbarSites ∧
    (∀ st : Fin 2, ∀ b : Bool, (Correction.Site.oFree st b).pc ∈ Assumptions.clusterMbarSites) ∧
    (∀ st : Fin 2, (Correction.Site.oWait st).pc ∈ Assumptions.clusterMbarSites) := by
  refine ⟨by decide, by decide, fun st b => ?_, fun st => ?_⟩
  · fin_cases st <;> cases b <;> decide
  · fin_cases st <;> decide


/-- The instruction at `pc` is a `ret`. -/
@[expose] def retAt (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .ret⟩ | some ⟨_, .exit⟩ => true
  | _ => false

private theorem corr_ret_site_fst_0 (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    retAt (Correction.Site.fst 0 j h el).pc = false := by
  fin_cases j <;> fin_cases h <;> fin_cases el <;>
    simp only [Correction.Site.pc] <;> decide +kernel

private theorem corr_ret_site_fst_1 (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    retAt (Correction.Site.fst 1 j h el).pc = false := by
  fin_cases j <;> fin_cases h <;> fin_cases el <;>
    simp only [Correction.Site.pc] <;> decide +kernel

private theorem corr_ret_site_rld (st : Fin 2) (j : Fin 8) :
    retAt (Correction.Site.rld st j).pc = false ∧
    retAt (Correction.Site.rldW st j).pc = false ∧
    retAt (Correction.Site.rst st j).pc = false ∧
    retAt (Correction.Site.fld st j).pc = false ∧
    retAt (Correction.Site.fldW st j).pc = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (fin_cases st <;> fin_cases j <;> simp only [Correction.Site.pc] <;> decide +kernel)

/-- Only the exit site of the correction is a `ret`. -/
theorem corr_ret_site (s : Correction.Site) (hs : s ≠ .exit) : retAt s.pc = false := by
  cases s with
  | exit => exact absurd rfl hs
  | fst st j h el =>
    fin_cases st
    · exact corr_ret_site_fst_0 j h el
    · exact corr_ret_site_fst_1 j h el
  | rld st j => exact (corr_ret_site_rld st j).1
  | rldW st j => exact (corr_ret_site_rld st j).2.1
  | rst st j => exact (corr_ret_site_rld st j).2.2.1
  | fld st j => exact (corr_ret_site_rld st j).2.2.2.1
  | fldW st j => exact (corr_ret_site_rld st j).2.2.2.2
  | setMaxReg | bar0 | tailWait | barEnd => simp only [Correction.Site.pc]; decide +kernel
  | free st | credit st | vote st | rwait st | ldL st | oWait st | fWait st | fence st
  | staged st =>
    fin_cases st <;> simp only [Correction.Site.pc] <;> decide +kernel
  | sync st gen => fin_cases st <;> cases gen <;> simp only [Correction.Site.pc] <;> decide +kernel
  | ldA a => fin_cases a <;> simp only [Correction.Site.pc] <;> decide +kernel
  | oFree st fin => fin_cases st <;> cases fin <;> simp only [Correction.Site.pc] <;> decide +kernel

/-- The role's trips are the key blocks. -/
theorem corr_trips_eq (hpre : Pre P L mem0) : Correction.trips L = kvBlocks P := by
  rw [Correction.trips, kvBlocks, skOf_eq hpre]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A correction thread's named-barrier event**: the start or end barrier (`bar 2, 416`), or a
sync of one of its statistics barriers. -/
theorem corr_bar {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    (id = 2 ∧ cnt = some 416) ∨
      (cnt = some 64 ∧ m = .sync ∧ ∃ st < 2, id = warpOf L g - 5 + 4 * st) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  have hkw := corr_kOf hw hw'
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  cases site <;> simp at hk
  · exact .inl ⟨hk.1, hk.2.1⟩
  · rename_i st _
    refine .inr ⟨hk.2.1, hk.2.2, st.val, st.isLt, ?_⟩
    rw [hk.1, hkw]; omega
  · exact .inl ⟨hk.1, hk.2.1⟩

/-- **The statistics-barrier ordinal of a correction thread** is its count of syncs there. -/
theorem corr_barOrd {g : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (i : Nat)
    {id : Nat} (hid : id ≠ 2) :
    barOrd X g i id = barEvents id 64 .sync ((X.tr g).take i) := by
  unfold barOrd barEvents
  apply List.countP_congr
  intro x hx
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨pc, k⟩ := x
  constructor
  · intro h
    cases k <;> simp only [Execution.isBarId, beq_iff_eq, reduceCtorEq] at h
    rename_i id' cnt m
    subst h
    rcases corr_bar hpre hX ht hw hw' hj with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact absurd rfl hid
    · simp [barIs]
  · intro h
    cases k <;> simp only [barIs] at h
    all_goals (try split at h) <;> simp_all [Execution.isBarId]


/-- **A correction thread's arrival**: one arrival without bytes, at a credit site on its stage's
statistics barrier, at a staged site on the stage's staged barrier, or at an O-free site on the
leader's P-ready barrier of the stage. -/
theorem corr_arrive {g i pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive m tx cnt rel sc⟩) :
    tx = 0 ∧ cnt = 1 ∧ ∃ d : Correction.D,
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧ d.site.pc = pc ∧
      ((∃ a : Fin 6, d.site = .credit a ∧ m = Correction.ownLoc L g (240 + 8 * (a.val % 2))) ∨
        (∃ st : Fin 2, d.site = .staged st ∧ m = Correction.ownLoc L g (256 + 8 * st.val)) ∨
        (∃ st : Fin 2, (d.site = .free st ∨ ∃ b, d.site = .oFree st b) ∧
          m = Correction.leadLoc L g (144 + 8 * st.val))) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hJ, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨hpc, hk⟩ := hev (by simp)
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  have hin {l : Loc} {tx' cnt' : Nat} (h : ∃ rel' sc', Kind.arrive m tx cnt rel sc =
      Kind.arrive l tx' cnt' rel' sc') : m = l ∧ tx = tx' ∧ cnt = cnt' := by
    obtain ⟨_, _, h⟩ := h
    injection h with h1 h2 h3
    exact ⟨h1, h2, h3⟩
  cases site
  case free st =>
    obtain ⟨h1, h2, h3⟩ := hin hk
    exact ⟨h2, h3, _, hσ, hJ, hi, hpc.symm, .inr (.inr ⟨st, .inl rfl, h1⟩)⟩
  case credit a0 =>
    obtain ⟨h1, h2, h3⟩ := hin hk
    exact ⟨h2, h3, _, hσ, hJ, hi, hpc.symm, .inl ⟨a0, rfl, h1⟩⟩
  case oFree st b =>
    obtain ⟨h1, h2, h3⟩ := hin hk
    exact ⟨h2, h3, _, hσ, hJ, hi, hpc.symm, .inr (.inr ⟨st, .inr ⟨b, rfl⟩, h1⟩)⟩
  case staged st =>
    obtain ⟨h1, h2, h3⟩ := hin hk
    exact ⟨h2, h3, _, hσ, hJ, hi, hpc.symm, .inr (.inl ⟨st, rfl, h1⟩)⟩
  all_goals exfalso
  all_goals simp at hk

/-- **`StatsFacts.corr_credit`**: a correction thread's credit arrival of stage `st` follows one
more sync of its statistics barrier of the stage than its earlier credit arrivals. -/
theorem StatsFacts_corr_credit {g i pc st tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (_hg : g < L.threads) (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive m tx cnt rel sc⟩) (hm : m = statsBar L (ctaOf L g) st) :
    arrivals m ((X.tr g).take i) + 1 = barOrd X g i (warpOf L g - 5 + 4 * st) := by
  obtain ⟨-, -, d, -, hc, hi, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
  have hkw := corr_kOf hw hw'
  have hT := corr_trips_pos hpre
  rw [corr_barOrd hpre hX ht hw hw' i (by omega)]
  subst hm
  rcases hs with ⟨a, hsa, hma⟩ | ⟨st', -, hma⟩ | ⟨st', -, hma⟩
  · have hst' := corr_credit_site hma.symm
    subst hst'
    have h1 := hc.credit (a.val % 2) (by omega)
    have h2 := hc.sync (a.val % 2) (by omega)
    have hid : warpOf L g - 5 + 4 * (a.val % 2) = Correction.kOf L g + 3 + 4 * (a.val % 2) := by
      omega
    rw [hid, h2, hma, h1]
    have htr := hi.trip
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hsa htr ⊢
    subst hsa
    fin_cases a <;>
      simp [Correction.creditPos, Correction.syncPos, Correction.Site.inTrip] at htr ⊢ <;> omega
  · simp only [Correction.ownLoc, statsBar, Correction.sb, Loc.mk.injEq] at hma
    omega
  · simp only [Correction.leadLoc, statsBar, Correction.sb, Loc.mk.injEq] at hma
    omega


/-- **A correction thread's poll**: of its stage's O-full barrier with the parity of its item, of
its stage's staging-free barrier or (at the tail) of stage 1's, with the parity of the next
item. -/
theorem corr_wait {g i pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ d : Correction.D,
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧ d.site.pc = pc ∧
      ((∃ st : Fin 2, d.site = .oWait st ∧ m = Correction.ownLoc L g (192 + 8 * st.val) ∧
          p = d.i % 2) ∨
        (∃ st : Fin 2, d.site = .fWait st ∧ m = Correction.ownLoc L g (272 + 8 * st.val) ∧
          p = (d.i + 1) % 2) ∨
        (d.site = .tailWait ∧ m = Correction.ownLoc L g 280 ∧ p = (d.i + 1) % 2)) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hJ, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨hpc, hk⟩ := hev (by simp)
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  have hin {l : Loc} {p' : Nat} (h : ∃ ok' acq' sc', Kind.wait m p ok acq sc =
      Kind.wait l p' ok' acq' sc') : m = l ∧ p = p' := by
    obtain ⟨_, _, _, h⟩ := h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  cases site
  case oWait st =>
    obtain ⟨h1, h2⟩ := hin hk
    exact ⟨_, hσ, hJ, hi, hpc.symm, .inl ⟨st, rfl, h1, h2⟩⟩
  case fWait st =>
    obtain ⟨h1, h2⟩ := hin hk
    exact ⟨_, hσ, hJ, hi, hpc.symm, .inr (.inl ⟨st, rfl, h1, h2⟩)⟩
  case tailWait =>
    obtain ⟨h1, h2⟩ := hin hk
    exact ⟨_, hσ, hJ, hi, hpc.symm, .inr (.inr ⟨rfl, h1, h2⟩)⟩
  all_goals exfalso
  all_goals simp at hk

/-- **`StatsFacts.bar_form`, correction part.** -/
theorem Facts.Corr.bar_form {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) : (id = 2 ∧ cnt = some 416) ∨
      (cnt = some 64 ∧ ((warpOf L g < 8 ∧ id = warpOf L g + 3 ∧ m = .arrive) ∨
        (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ (id = warpOf L g - 5 ∨ id = warpOf L g - 1) ∧
          m = .sync))) := by
  rcases corr_bar hpre hX ht hw hw' he with h | ⟨h1, h2, st, hst, rfl⟩
  · exact .inl h
  · refine .inr ⟨h1, .inr ⟨hw, hw', ?_, h2⟩⟩
    rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
    · exact .inl (by omega)
    · exact .inr (by omega)

/-- **`StatsFacts.credit_arrive`, correction part.** -/
theorem Facts.Corr.credit_arrive {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive (statsBar L c st) tx cnt rel sc⟩) :
    8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true := by
  obtain ⟨htx, hcnt, d, -, -, -, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
  refine ⟨hw, hw', ?_, htx, hcnt, (Static.arrive_attr hX he).1⟩
  rcases hs with ⟨a, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', -, hm⟩ <;>
    simp only [Correction.ownLoc, Correction.leadLoc, statsBar, Correction.sb,
      Loc.mk.injEq] at hm <;> omega

/-- **`OutputFacts.staged_arrive`, correction part.** -/
theorem Facts.Corr.staged_arrive {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive (stagedBar L c st) tx cnt rel sc⟩) :
    8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (stagedBar L c st) ((X.tr g).take i) + 1 ≤
        okPolls (freeBar L c st) ((X.tr g).take i) := by
  obtain ⟨htx, hcnt, d, -, hc, -, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
  have hrel := (Static.arrive_attr hX he).1
  rcases hs with ⟨a, -, hm⟩ | ⟨st', hsd, hm⟩ | ⟨st', -, hm⟩
  · simp only [Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm
    obtain ⟨-, rfl, hst'⟩ := hm
    have hst'' : st = st'.val := by omega
    subst hst''
    refine ⟨hw, hw', rfl, htx, hcnt, hrel, ?_⟩
    have h1 := hc.staged st'.val st'.isLt
    have h2 := hc.oFree st'.val st'.isLt
    simp only [Correction.ownLoc, Correction.sb] at h1 h2
    simp only [stagedBar, freeBar]
    rw [h1, h2]
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hsd ⊢
    subst hsd
    fin_cases st' <;> simp [Correction.stagedPos, Correction.fPos]
  · simp only [Correction.leadLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega

/-- **`PReadyFacts.p_arrive`, correction part.** -/
theorem Facts.Corr.p_arrive {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive (pReadyBar L c st) tx cnt rel sc⟩) :
    leadCta (ctaOf L g) = c ∧
      ((warpOf L g < 8 ∧ warpOf L g / 4 = st) ∨ (8 ≤ warpOf L g ∧ warpOf L g < 12)) ∧
      tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster := by
  obtain ⟨htx, hcnt, d, -, -, -, hpc, hs⟩ := corr_arrive hpre hX ht hw hw' he
  have hat := Static.arrive_attr hX he
  obtain ⟨hc0, hc1, hcf, -⟩ := corr_clusterSites
  rcases hs with ⟨a, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', hsd, hm⟩
  · simp only [Correction.ownLoc, pReadyBar, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.ownLoc, pReadyBar, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.leadLoc, pReadyBar, Correction.sb, Loc.mk.injEq] at hm
    refine ⟨by simp only [leadCta]; omega, .inr ⟨hw, hw'⟩, htx, hcnt, hat.1, hat.2 ?_⟩
    rw [← hpc]
    rcases hsd with h | ⟨b, h⟩ <;> rw [h]
    · fin_cases st'
      · exact hc0
      · exact hc1
    · exact hcf st' b

/-- **`OFullFacts.o_poll`, correction part.** -/
theorem Facts.Corr.o_poll {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (oFullBar L c st) p ok acq sc⟩) :
    ctaOf L g = c ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12 ∧
      p % 2 = okPolls (oFullBar L c st) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  obtain ⟨d, -, hc, -, hpc, hs⟩ := corr_wait hpre hX ht hw hw' he
  have hat := Static.wait_attr hX he
  rcases hs with ⟨st', hsd, hm, hp⟩ | ⟨st', -, hm, -⟩ | ⟨-, hm, -⟩
  · simp only [Correction.ownLoc, oFullBar, Correction.sb, Loc.mk.injEq] at hm
    obtain ⟨-, rfl, hst'⟩ := hm
    have hst'' : st = st'.val := by omega
    subst hst''
    refine ⟨rfl, hw, hw', ?_, fun _ => ⟨hat.1, hat.2 ?_⟩⟩
    · have h1 := hc.oFull st'.val st'.isLt
      rw [show oFullBar L (ctaOf L g) st'.val = Correction.ownLoc L g (192 + 8 * st'.val) by
        simp only [oFullBar, Correction.ownLoc, Correction.sb], h1, hp]
      obtain ⟨site, i', tt, aw, aa, o⟩ := d
      simp only at hsd ⊢
      subst hsd
      fin_cases st' <;> simp [Correction.oPos]
    · rw [← hpc, hsd]; exact corr_clusterSites.2.2.2 st'
  · simp only [Correction.ownLoc, oFullBar, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.ownLoc, oFullBar, Correction.sb, Loc.mk.injEq] at hm; omega

/-- **`OutputFacts.free_poll`, correction part.** -/
theorem Facts.Corr.free_poll {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (freeBar L c st) p ok acq sc⟩) :
    8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧
      p % 2 = (okPolls (freeBar L c st) ((X.tr g).take i) + 1) % 2 ∧ (ok = true → acq = true) := by
  obtain ⟨d, -, hc, -, -, hs⟩ := corr_wait hpre hX ht hw hw' he
  have hat := Static.wait_attr hX he
  have hfree : ∀ s : Nat, s < 2 → freeBar L (ctaOf L g) s = Correction.ownLoc L g (272 + 8 * s) :=
    fun s _ => by simp only [freeBar, Correction.ownLoc, Correction.sb]
  rcases hs with ⟨st', -, hm, -⟩ | ⟨st', hsd, hm, hp⟩ | ⟨hsd, hm, hp⟩
  · simp only [Correction.ownLoc, freeBar, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.ownLoc, freeBar, Correction.sb, Loc.mk.injEq] at hm
    obtain ⟨-, rfl, hst'⟩ := hm
    have hst'' : st = st'.val := by omega
    subst hst''
    refine ⟨hw, hw', rfl, ?_, fun _ => hat.1⟩
    rw [hfree _ st'.isLt, hc.oFree st'.val st'.isLt, hp]
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hsd ⊢
    subst hsd
    fin_cases st' <;> simp [Correction.fPos]
  · simp only [Correction.ownLoc, freeBar, Correction.sb, Loc.mk.injEq] at hm
    obtain ⟨-, rfl, hst'⟩ := hm
    obtain rfl : st = 1 := by omega
    refine ⟨hw, hw', rfl, ?_, fun _ => hat.1⟩
    rw [hfree 1 (by decide), hc.oFree 1 (by decide), hp]
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hsd ⊢
    subst hsd
    simp [Correction.fPos]


/-- **A correction thread's exit** is at the exit site. -/
theorem corr_exit_state {g k pc : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ d : Correction.D, V5.Frame.stateAt (code L) X g k = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take k) ∧ Correction.Inv L g d ∧ d.site = .exit := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hJ, hi, -, hc, hf, -⟩
  · cases hk
  refine ⟨d, hσ, hJ, hi, ?_⟩
  by_contra hs
  have hr := corr_ret_site d.site hs
  obtain ⟨gd, op⟩ := ins
  rcases fires_exit_op hf rfl with hop | hop <;>
    (simp only at hop; subst hop; simp [retAt, hc] at hr)

/-- **`ExitFacts.corr_exit`**: at its exit a correction thread has polled each stage's O-full
barrier once per item of its cluster. -/
theorem ExitFacts_corr_exit {g k pc u st : Nat} (_hg : g < L.threads) (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, k) = some ⟨pc, .exit⟩) (hst : st < 2)
    (hu : workOf L g u < totOf L) :
    u < okPolls (oFullBar L (ctaOf L g) st) ((X.tr g).take k) := by
  obtain ⟨d, -, hc, hi, hs⟩ := corr_exit_state hpre hX ht hw hw' he
  have h1 := hc.oFull st hst
  rw [show oFullBar L (ctaOf L g) st = Correction.ownLoc L g (192 + 8 * st) by
    simp only [oFullBar, Correction.ownLoc, Correction.sb], h1]
  have hti := hi.tail (by rw [hs]; rfl) (by rw [hs]; simp) (by rw [hs]; simp)
    (fun _ => by rw [hs]; simp)
  have hu' := (Correction.lt_items_iff (g := g) hpre).mpr hu
  rw [hti]
  omega

/-- A correction thread with no start-barrier event before event `b` has no event on barrier 2
there. -/
theorem corr_barOrd2_zero {g b : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (h0 : barEvents 2 416 .sync ((X.tr g).take b) = 0)
    (h1 : barEvents 2 416 .arrive ((X.tr g).take b) = 0) : barOrd X g b 2 = 0 := by
  unfold barOrd
  apply List.countP_eq_zero.mpr
  intro x hx hb
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp only [Execution.isBarId, beq_iff_eq, reduceCtorEq] at hb
  rename_i id cnt m
  subst hb
  rcases corr_bar hpre hX ht hw hw' hj with ⟨-, rfl⟩ | ⟨-, -, st, -, hid⟩
  · cases m
    · rw [barEvents, List.countP_eq_zero] at h0
      exact absurd (h0 _ hx) (by simp [barIs])
    · rw [barEvents, List.countP_eq_zero] at h1
      exact absurd (h1 _ hx) (by simp [barIs])
  · omega

/-- **`TmemLifeFacts.corr_items`**: a correction thread's barrier-2 event of ordinal 1 (its end
barrier) follows one successful O-full poll of each stage per item of its cluster. -/
theorem TmemLifeFacts_corr_items {h b pc st I : Nat} {cnt : Option Nat} {m : BarMode}
    (_hh : h < L.threads) (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12)
    (he : X.get (h, b) = some ⟨pc, .bar 2 cnt m⟩) (hb : barOrd X h b 2 = 1) (hst : st < 2)
    (hI : workOf L h I < totOf L) :
    I + 1 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take b) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  have hkw := corr_kOf hw hw'
  have hI' := (Correction.lt_items_iff (g := h) hpre).mpr hI
  have h1 := hc.oFull st hst
  rw [show oFullBar L (ctaOf L h) st = Correction.ownLoc L h (192 + 8 * st) by
    simp only [oFullBar, Correction.ownLoc, Correction.sb], h1]
  have hb2 := hc.bar2
  have hti := hi.tail
  have hst0 := hi.start
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  cases site <;> simp at hk
  · simp only [Correction.bar2Sync, Correction.bar2Arrive] at hb2
    rw [corr_barOrd2_zero hpre hX ht hw hw' hb2.1 hb2.2] at hb
    cases hb
  · omega
  · simp only at hti
    have := hti rfl (by simp) (by simp) (fun _ => by simp)
    simp only [Correction.oPos]
    omega

/-- **`OlderFacts.corr_stats_sync`**: a correction thread's sync on a statistics barrier is of an
item of its cluster. -/
theorem OlderFacts_corr_stats_sync {g j pc id : Nat} {cnt : Option Nat} (_hg : g < L.threads)
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (he : X.IsBarrier (g, j) id cnt pc)
    (hid : id ≠ 2) :
    ∃ u, workOf L g u < totOf L ∧ barOrd X g j id < (kvBlocks P + 1) * (u + 1) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  have hkw := corr_kOf hw hw'
  rw [corr_barOrd hpre hX ht hw hw' j hid, ← corr_trips_eq hpre]
  have htr := hi.trip
  have hit := hi.item
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  cases site <;> simp at hk
  case sync st gen =>
    obtain ⟨rfl, -, -⟩ := hk
    have hi' := hit rfl
    refine ⟨i, (Correction.lt_items_iff (g := g) hpre).mp hi', ?_⟩
    have hs := hc.sync st.val st.isLt
    rw [hs]
    simp only at htr
    fin_cases st <;> cases gen <;>
      simp [Correction.syncPos, Correction.Site.inTrip] at htr ⊢ <;> nlinarith
  all_goals exact absurd hk.1 hid

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrWarp =====
/-! # The correction warps' named-barrier events agree across lanes (`BarAgree`)

A correction thread's named-barrier events are its start barrier, the syncs of its two statistics
barriers (both generations of the first and the last part of each item, one per stage per loop
trip) and its end barrier (`corr_bar`); each is fixed by its site (`barEv`). Its count of earlier
named-barrier events is the sum of the four counts of `Correction.Counts` (`corr_barCount`), a
function of the site, the item and the trip (`barPos`) that is one-to-one on the barrier sites
given the item count and the trips. Two lanes of a warp have one cluster, so one item count, and
one warp index, so their `n`-th named-barrier events are one event (`Cross.barAgree_corr`).

A correction poll's site is fixed by its position (the five poll sites are at distinct positions),
so its object is (`corr_wait`). Its parity is its item's: at an O-full or stage-0 free poll the
item is the round (the object is polled at that position only, `Counts.oFull`, `Counts.oFree`);
at a stage-1 free poll the round as well, since the tail's polls of the object come after the last
item (`Counts.oFree` is monotone); at the tail it is the item count. Hence two lanes polling at
one position in one round poll one object with one parity (`Cross.pollAgree_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The named-barrier event of a correction barrier site. -/
@[expose] def barEv (L : Launch) (g : Nat) : Correction.Site → Event
  | .bar0 => ⟨(Correction.Site.bar0).pc, .bar 2 (some 416) .sync⟩
  | .sync st gen => ⟨(Correction.Site.sync st gen).pc,
      .bar (Correction.kOf L g + 3 + 4 * st.val) (some 64) .sync⟩
  | .barEnd => ⟨(Correction.Site.barEnd).pc, .bar 2 (some 416) .arrive⟩
  | s => ⟨s.pc, .exit⟩

/-- The named-barrier events before a barrier site: `1 + (2 n + 2) i` before an item's syncs. -/
@[expose] def barPos (L : Launch) (d : Correction.D) : Nat :=
  let n := Correction.trips L
  match d.site with
  | .sync 0 .first => 1 + (2 * n + 2) * d.i
  | .sync 1 .first => 1 + (2 * n + 2) * d.i + 1
  | .sync st .loop => 1 + (2 * n + 2) * d.i + (2 + 2 * d.t + st.val)
  | .sync st .last => 1 + (2 * n + 2) * d.i + (2 * n + st.val)
  | .barEnd => 1 + (2 * n + 2) * d.i
  | _ => 0

theorem barIs_both {id id' c c' : Nat} {m m' : BarMode} {x : Event} (h1 : barIs id c m x = true)
    (h2 : barIs id' c' m' x = true) : id = id' ∧ m = m' := by
  obtain ⟨pc, k⟩ := x
  cases k <;> simp only [barIs, Bool.false_eq_true] at h1 h2
  rename_i i0 cnt m0
  cases cnt <;> simp_all

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A correction thread's named-barrier event is its barrier site's.** -/
theorem corr_bar_ev {g i : Nat} {x : Event} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (hx : X.get (g, i) = some x) (hb : Execution.isBar x = true) :
    ∃ d : Correction.D, Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      (d.site = .bar0 ∨ (∃ st gen, d.site = .sync st gen) ∨ d.site = .barEnd) ∧
      x = barEv L g d.site := by
  obtain ⟨pc, k⟩ := x
  cases k <;> simp only [Execution.isBar, Bool.false_eq_true] at hb
  rename_i id cnt m
  rcases corr_origin hpre hX ht hx hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨hpc, hk⟩ := hev (by simp)
  obtain ⟨site, i', tt, aw, a, o'⟩ := d
  simp only at hpc
  subst hpc
  cases site
  case bar0 => exact ⟨_, hc, hi, .inl rfl, by simp only at hk; rw [hk]; rfl⟩
  case sync st gen =>
    exact ⟨_, hc, hi, .inr (.inl ⟨st, gen, rfl⟩), by simp only at hk; rw [hk]; rfl⟩
  case barEnd => exact ⟨_, hc, hi, .inr (.inr rfl), by simp only at hk; rw [hk]; rfl⟩
  all_goals exfalso
  all_goals simp at hk

/-- **A correction thread's count of named-barrier events** is the sum of its counts of the start
and end barriers and of the syncs of its two statistics barriers. -/
theorem corr_barCount {g : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (i : Nat) :
    ((X.tr g).take i).countP Execution.isBar =
      barEvents 2 416 .sync ((X.tr g).take i) + barEvents 2 416 .arrive ((X.tr g).take i) +
        barEvents (Correction.kOf L g + 3 + 4 * 0) 64 .sync ((X.tr g).take i) +
        barEvents (Correction.kOf L g + 3 + 4 * 1) 64 .sync ((X.tr g).take i) := by
  have hkw := corr_kOf hw hw'
  have hk4 := corr_kOf hw hw'
  unfold barEvents
  rw [← countP_or_disj, ← countP_or_disj, ← countP_or_disj]
  · apply List.countP_congr
    intro x hx
    obtain ⟨j, -, hj⟩ := get_of_mem_take hx
    obtain ⟨pc, k⟩ := x
    constructor
    · intro h
      cases k <;> simp only [Execution.isBar, Bool.false_eq_true] at h
      rename_i id cnt m
      rcases corr_bar hpre hX ht hw hw' hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl, st, hst, rfl⟩
      · cases m <;> simp [barIs]
      · rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl <;> simp [barIs] <;> omega
    · intro h
      cases k <;> simp_all [barIs, Execution.isBar]
  · intro x _ ⟨h1, h2⟩
    simp only [Bool.or_eq_true] at h1
    rcases h1 with (h1 | h1) | h1 <;> obtain ⟨he, hm⟩ := barIs_both h1 h2 <;> omega
  · intro x _ ⟨h1, h2⟩
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1 <;> obtain ⟨he, hm⟩ := barIs_both h1 h2 <;> omega
  · intro x _ ⟨h1, h2⟩
    obtain ⟨he, hm⟩ := barIs_both h1 h2
    cases hm

/-- **The count of named-barrier events at a correction barrier site** is its `barPos`. -/
theorem corr_barPos {g i : Nat} {d : Correction.D} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (hc : Correction.Counts L g d ((X.tr g).take i)) (hi : Correction.Inv L g d)
    (hs : d.site = .bar0 ∨ (∃ st gen, d.site = .sync st gen) ∨ d.site = .barEnd) :
    ((X.tr g).take i).countP Execution.isBar = barPos L d := by
  rw [corr_barCount hpre hX ht hw hw' i, hc.bar2.1, hc.bar2.2, hc.sync 0 (by decide),
    hc.sync 1 (by decide)]
  have hst0 := hi.start
  obtain ⟨site, i', tt, aw, a, o⟩ := d
  simp only at hs hst0 ⊢
  rcases hs with rfl | ⟨st, gen, rfl⟩ | rfl
  · obtain rfl := hst0 (.inr (.inl rfl))
    simp [Correction.bar2Sync, Correction.bar2Arrive, Correction.syncPos, barPos]
  · fin_cases st <;> cases gen <;>
      simp [Correction.bar2Sync, Correction.bar2Arrive, Correction.syncPos, barPos] <;> ring
  · simp [Correction.bar2Sync, Correction.bar2Arrive, Correction.syncPos, barPos]; ring

/-- **`BarAgree`, correction part**: two lanes of a correction warp make one named-barrier event
as their `n`-th. -/
theorem Cross.barAgree_corr {g h i j : Nat} {x y : Event} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hsw : SameWarp L g h) (hx : X.get (g, i) = some x)
    (hy : X.get (h, j) = some y) (hbx : Execution.isBar x = true)
    (hby : Execution.isBar y = true)
    (hcnt : ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar) :
    x = y := by
  obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hsw
  have hwh : warpOf L h = warpOf L g := by simp only [warpOf]; omega
  have hkk : Correction.kOf L h = Correction.kOf L g := by
    simp only [Correction.kOf, Correction.tidOf]; omega
  have hitems : Correction.items L h = Correction.items L g := by
    simp only [Correction.items, clusterOf, ctaOf] at *; rw [hcta]
  obtain ⟨d, hc, hi, hs, rfl⟩ := corr_bar_ev hpre hX ht hw hw' hx hbx
  obtain ⟨d', hc', hi', hs', rfl⟩ := corr_bar_ev hpre hX ht (by omega) (by omega) hy hby
  rw [corr_barPos hpre hX ht hw hw' hc hi hs,
    corr_barPos hpre hX ht (by omega) (by omega) hc' hi' hs'] at hcnt
  have hT := corr_trips_pos hpre
  have hbE : d.site = .barEnd → d.i = Correction.items L g := fun h =>
    hi.tail (by rw [h]; rfl) (by rw [h]; simp) (by rw [h]; simp) (fun _ => by rw [h]; simp)
  have hbE' : d'.site = .barEnd → d'.i = Correction.items L h := fun h' =>
    hi'.tail (by rw [h']; rfl) (by rw [h']; simp) (by rw [h']; simp) (fun _ => by rw [h']; simp)
  have ha := hi.item
  have ha' := hi'.item
  have hb := hi.tail
  have hb' := hi'.tail
  have hc0 := hi.trip
  have hc0' := hi'.trip
  obtain ⟨site, I, t, aw, a, o⟩ := d
  obtain ⟨site', I', t', aw', a', o'⟩ := d'
  simp only at hs hs' ha ha' hb hb' hc0 hc0' hcnt hbE hbE' ⊢
  rw [hitems] at ha' hb' hbE'
  have hsep : (I = I' ∧ (2 * Correction.trips L + 2) * I = (2 * Correction.trips L + 2) * I') ∨
      (I < I' ∧ (2 * Correction.trips L + 2) * I + (2 * Correction.trips L + 2) ≤
        (2 * Correction.trips L + 2) * I') ∨
      (I' < I ∧ (2 * Correction.trips L + 2) * I' + (2 * Correction.trips L + 2) ≤
        (2 * Correction.trips L + 2) * I) := by
    rcases Nat.lt_trichotomy I I' with hlt | rfl | hlt
    · have := Nat.mul_le_mul_left (2 * Correction.trips L + 2) (show I + 1 ≤ I' by omega)
      rw [Nat.mul_add] at this; omega
    · exact .inl ⟨rfl, rfl⟩
    · have := Nat.mul_le_mul_left (2 * Correction.trips L + 2) (show I' + 1 ≤ I by omega)
      rw [Nat.mul_add] at this; omega
  have hst0 := hi.start
  have hst0' := hi'.start
  simp only at hst0 hst0'
  rcases hs with rfl | ⟨st, gen, rfl⟩ | rfl <;> rcases hs' with rfl | ⟨st', gen', rfl⟩ | rfl
  all_goals (try fin_cases st)
  all_goals (try fin_cases st')
  all_goals (try cases gen)
  all_goals (try cases gen')
  all_goals (try dsimp only at hcnt ha ha' hb hb' hc0 hc0' hbE hbE' ⊢)
  all_goals simp only [Fin.zero_eta, Fin.mk_one, barPos, barEv, Correction.Site.inItem,
    Correction.Site.inTrip,
    Fin.isValue, Fin.val_zero, Fin.val_one, Bool.false_eq_true, IsEmpty.forall_iff,
    forall_const] at hcnt ha ha' hb hb' hc0 hc0' hbE hbE' ⊢
  all_goals (try rw [hkk])
  all_goals (exfalso; omega)


omit hpre hX ht in
/-- The poll sites of the correction are at distinct positions. -/
theorem corr_wait_pc_inj {s s' : Correction.Site}
    (hs : s = .oWait 0 ∨ s = .oWait 1 ∨ s = .fWait 0 ∨ s = .fWait 1 ∨ s = .tailWait)
    (hs' : s' = .oWait 0 ∨ s' = .oWait 1 ∨ s' = .fWait 0 ∨ s' = .fWait 1 ∨ s' = .tailWait)
    (h : s.pc = s'.pc) : s = s' := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (revert h; decide)

/-- A correction poll in normal form: its site, object and parity. -/
theorem corr_wait' {g i pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ d : Correction.D, Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      d.site.pc = pc ∧
      (d.site = .oWait 0 ∨ d.site = .oWait 1 ∨ d.site = .fWait 0 ∨ d.site = .fWait 1 ∨
        d.site = .tailWait) ∧
      m = Correction.ownLoc L g (match d.site with
        | .oWait st => 192 + 8 * st.val | .fWait st => 272 + 8 * st.val | _ => 280) ∧
      p = (match d.site with | .oWait _ => d.i % 2 | _ => (d.i + 1) % 2) := by
  obtain ⟨d, -, hc, hi, hpc, hs⟩ := corr_wait hpre hX ht hw hw' he
  refine ⟨d, hc, hi, hpc, ?_⟩
  rcases hs with ⟨st, hsd, rfl, rfl⟩ | ⟨st, hsd, rfl, rfl⟩ | ⟨hsd, rfl, rfl⟩ <;> rw [hsd] <;>
    (try fin_cases st) <;> simp

/-- At a correction poll position, the round counts the successful polls of the position's
object (for the O-full and stage-0 free objects, polled at one position only). -/
theorem corr_round_eq {g k off : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    {s : Correction.Site} (hso : (s = .oWait 0 ∧ off = 192) ∨ (s = .oWait 1 ∧ off = 200) ∨
      (s = .fWait 0 ∧ off = 272)) :
    pollRound s.pc ((X.tr g).take k) = okPolls (Correction.ownLoc L g off) ((X.tr g).take k) := by
  unfold pollRound okPolls
  apply List.countP_congr
  intro x hx
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨xpc, xk⟩ := x
  cases xk
  case wait m' p' ok' acq' sc' =>
    cases ok'
    · simp [okPollAt, okPoll, sourceWaitSuccess]
    · obtain ⟨d, -, -, hpc, hs', hm, -⟩ := corr_wait' hpre hX ht hw hw' hj
      subst hpc
      simp only [okPollAt, okPoll, sourceWaitSuccess, beq_iff_eq, decide_eq_true_eq, hm]
      rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hs' with h' | h' | h' | h' | h' <;> rw [h'] <;>
        simp [Correction.ownLoc, Correction.sb, Correction.Site.pc]
  all_goals simp [okPollAt, okPoll, sourceWaitSuccess]

/-- At a stage-1 free poll the round is the item: the tail's polls of the object come after the
last item. -/
theorem corr_round_f1 {g k : Nat} {d : Correction.D} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hc : Correction.Counts L g d ((X.tr g).take k))
    (hi : Correction.Inv L g d) (hs : d.site = .fWait 1) :
    pollRound (Correction.Site.fWait 1).pc ((X.tr g).take k) = d.i := by
  have hof : okPolls (Correction.ownLoc L g (272 + 8 * 1)) ((X.tr g).take k) = d.i := by
    have := hc.oFree 1 (by decide)
    simp only [Correction.fPos, hs] at this
    simpa using this
  rw [← hof]
  unfold pollRound okPolls
  apply List.countP_congr
  intro x hx
  obtain ⟨j, hjk, hj⟩ := get_of_mem_take hx
  obtain ⟨xpc, xk⟩ := x
  cases xk
  case wait m' p' ok' acq' sc' =>
    cases ok'
    · simp [okPollAt, okPoll, sourceWaitSuccess]
    · obtain ⟨d', hc', hi', hpc, hs', hm, -⟩ := corr_wait' hpre hX ht hw hw' hj
      simp only [okPollAt, okPoll, sourceWaitSuccess, beq_iff_eq, decide_eq_true_eq]
      rw [← hpc, hm]
      constructor
      · intro h
        rw [corr_wait_pc_inj hs' (by simp) h]
        simp
      · intro h
        simp only [Correction.ownLoc, Loc.mk.injEq, true_and, Correction.sb] at h
        rcases hs' with h' | h' | h' | h' | h'
        all_goals rw [h'] at h ⊢
        all_goals simp at h ⊢
        -- a tail poll before a stage-1 free poll: the free polls would decrease
        exfalso
        have htl := hi'.tail (by rw [h']; rfl) (by rw [h']; simp) (by rw [h']; simp)
          (fun _ => by rw [h']; simp)
        have hit := hi.item (by rw [hs]; rfl)
        have h1 := hc'.oFree 1 (by decide)
        simp only [Correction.fPos, h'] at h1
        have hmono := PTX.V5.Core.countP_take_mono (okPoll (Correction.ownLoc L g (272 + 8 * 1)))
          (X.tr g)
          hjk.le
        unfold okPolls at h1 hof
        omega
  all_goals simp [okPollAt, okPoll, sourceWaitSuccess]

/-- **`PollAgree`, correction part**: two lanes of a correction warp polling at one position in
one round poll one object with one parity. -/
theorem Cross.pollAgree_corr {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool}
    {sc sc' : MbarScope} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hsw : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k')) :
    m = m' ∧ p % 2 = p' % 2 := by
  obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hsw
  have hwh : warpOf L h = warpOf L g := by simp only [warpOf]; omega
  have hitems : Correction.items L h = Correction.items L g := by
    simp only [Correction.items, clusterOf, ctaOf] at *; rw [hcta]
  have hctah : ctaOf L h = ctaOf L g := by simp only [ctaOf]; omega
  obtain ⟨d, hc, hi, hpc, hs, rfl, rfl⟩ := corr_wait' hpre hX ht hw hw' he
  obtain ⟨d', hc', hi', hpc', hs', rfl, rfl⟩ := corr_wait' hpre hX ht (by omega) (by omega) he'
  have hss := corr_wait_pc_inj hs hs' (hpc.trans hpc'.symm)
  have hown : ∀ off, Correction.ownLoc L h off = Correction.ownLoc L g off := fun off => by
    simp only [Correction.ownLoc, hctah]
  refine ⟨by rw [hss, hown], ?_⟩
  rw [← hss] at hs' ⊢
  rcases hs with hsd | hsd | hsd | hsd | hsd
  · have r1 := corr_round_eq hpre hX ht (k := k) hw hw' (.inl ⟨hsd, rfl⟩)
    have r2 := corr_round_eq hpre hX ht (k := k') (g := h) (by omega) (by omega)
      (.inl ⟨hss ▸ hsd, rfl⟩)
    have o1 : okPolls (Correction.ownLoc L g 192) ((X.tr g).take k) = d.i + Correction.oPos 0 d :=
      hc.oFull 0 (by decide)
    have o2 : okPolls (Correction.ownLoc L h 192) ((X.tr h).take k') =
      d'.i + Correction.oPos 0 d' := hc'.oFull 0 (by decide)
    rw [← hpc] at hr
    rw [hsd] at hr r1
    rw [← hss, hsd] at r2
    rw [r1, r2, o1, o2, Correction.oPos, Correction.oPos, hsd, ← hss, hsd] at hr
    rw [hsd]; simp only at hr ⊢; omega
  · have r1 := corr_round_eq hpre hX ht (k := k) hw hw' (.inr (.inl ⟨hsd, rfl⟩))
    have r2 := corr_round_eq hpre hX ht (k := k') (g := h) (by omega) (by omega)
      (.inr (.inl ⟨hss ▸ hsd, rfl⟩))
    have o1 : okPolls (Correction.ownLoc L g 200) ((X.tr g).take k) = d.i + Correction.oPos 1 d :=
      hc.oFull 1 (by decide)
    have o2 : okPolls (Correction.ownLoc L h 200) ((X.tr h).take k') =
      d'.i + Correction.oPos 1 d' := hc'.oFull 1 (by decide)
    rw [← hpc] at hr
    rw [hsd] at hr r1
    rw [← hss, hsd] at r2
    rw [r1, r2, o1, o2, Correction.oPos, Correction.oPos, hsd, ← hss, hsd] at hr
    rw [hsd]; simp only at hr ⊢; omega
  · have r1 := corr_round_eq hpre hX ht (k := k) hw hw' (.inr (.inr ⟨hsd, rfl⟩))
    have r2 := corr_round_eq hpre hX ht (k := k') (g := h) (by omega) (by omega)
      (.inr (.inr ⟨hss ▸ hsd, rfl⟩))
    have o1 : okPolls (Correction.ownLoc L g 272) ((X.tr g).take k) = d.i + Correction.fPos 0 d :=
      hc.oFree 0 (by decide)
    have o2 : okPolls (Correction.ownLoc L h 272) ((X.tr h).take k') =
      d'.i + Correction.fPos 0 d' := hc'.oFree 0 (by decide)
    rw [← hpc] at hr
    rw [hsd] at hr r1
    rw [← hss, hsd] at r2
    rw [r1, r2, o1, o2, Correction.fPos, Correction.fPos, hsd, ← hss, hsd] at hr
    rw [hsd]; simp only at hr ⊢; omega
  · have r1 := corr_round_f1 hpre hX ht hw hw' hc hi hsd
    have r2 := corr_round_f1 hpre hX ht (by omega) (by omega) hc' hi' (hss ▸ hsd)
    rw [← hpc, hsd, r1, r2] at hr
    rw [hsd]; simp only; omega
  · have t1 := hi.tail (by rw [hsd]; rfl) (by rw [hsd]; simp) (by rw [hsd]; simp)
      (fun _ => by rw [hsd]; simp)
    have t2 := hi'.tail (by rw [← hss, hsd]; rfl) (by rw [← hss, hsd]; simp)
      (by rw [← hss, hsd]; simp) (fun _ => by rw [← hss, hsd]; simp)
    rw [hsd]; simp only
    rw [t1, t2, hitems]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrBars =====
/-! # The correction warps' named barriers: participants and counts at the exit

* A correction thread's named-barrier events are on barrier 2 or on its statistics barriers
  `statsId st (w - 8)`, whose participant warps include its own (`Cross.barMember_corr`, the
  correction part of `Cross.BarMember`).
* At its exit a correction thread has made its two events on barrier 2 and `(n + 1)` syncs per
  item of its cluster on each statistics barrier (`Cross.barExit_corr`, the correction part of
  `Cross.BarNoExit`: a correction lane with fewer events on a barrier has not exited). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem barIs_isBarId {id c : Nat} {m : BarMode} {x : Event} (h : barIs id c m x = true) :
    Execution.isBarId id x = true := by
  obtain ⟨pc, k⟩ := x
  cases k <;> simp only [barIs, Bool.false_eq_true] at h
  rename_i id' cnt m'
  cases cnt <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, -, -⟩ := h
  simp [Execution.isBarId]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **At its exit a correction thread has made all its named-barrier events**: two on barrier 2
and `(n + 1)` per item of its cluster on each statistics barrier. -/
theorem Cross.barExit_corr {g e pc : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, e) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 2) = 2 ∧
      ∀ st < 2, (X.tr g).countP (Execution.isBarId (statsId st (warpOf L g - 8))) =
        (Correction.trips L + 1) * Correction.items L g := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, -, hc, hi, hs⟩ := corr_exit_state hpre hX ht hw hw' he
  -- the exit is the trace's last event
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hlast := run_end_last hr he (.inr rfl)
  have htr : X.tr g = (X.tr g).take e ++ [⟨pc, .exit⟩] := by
    rw [← Option.toList_some, ← he, Execution.get, ← List.take_add_one, hlast, List.take_length]
  have hti := hi.tail (by rw [hs]; rfl) (by rw [hs]; simp) (by rw [hs]; simp)
    (fun _ => by rw [hs]; simp)
  have hkw := corr_kOf hw hw'
  refine ⟨?_, fun st hst => ?_⟩
  · rw [htr, List.countP_append]
    simp only [List.countP_singleton, Execution.isBarId, reduceCtorEq, ite_false, Nat.add_zero]
    -- the events on barrier 2 are the start and end barriers
    have h2 := hc.bar2
    simp only [Correction.bar2Sync, Correction.bar2Arrive, hs] at h2
    have hsplit : ((X.tr g).take e).countP (Execution.isBarId 2) =
        barEvents 2 416 .sync ((X.tr g).take e) + barEvents 2 416 .arrive ((X.tr g).take e) := by
      unfold barEvents
      rw [← countP_or_disj]
      · apply List.countP_congr
        intro x hx
        obtain ⟨j, -, hj⟩ := get_of_mem_take hx
        obtain ⟨xpc, k⟩ := x
        constructor
        · intro h
          cases k <;> simp only [Execution.isBarId, beq_iff_eq, reduceCtorEq] at h
          rename_i id cnt m
          subst h
          rcases corr_bar hpre hX ht hw hw' hj with ⟨-, rfl⟩ | ⟨-, -, st', -, hid⟩
          · cases m <;> simp [barIs]
          · omega
        · intro h
          rcases Bool.or_eq_true _ _ ▸ h with h | h <;> exact barIs_isBarId h
      · intro x _ ⟨h1, h2⟩
        obtain ⟨-, hm⟩ := barIs_both h1 h2
        cases hm
    rw [hsplit, h2.1, h2.2]
  · rw [htr, List.countP_append]
    simp only [List.countP_singleton, Execution.isBarId, reduceCtorEq, ite_false, Nat.add_zero]
    have hid : statsId st (warpOf L g - 8) = Correction.kOf L g + 3 + 4 * st := by
      simp only [statsId]; omega
    rw [hid]
    have hb := corr_barOrd hpre hX ht hw hw' e (id := Correction.kOf L g + 3 + 4 * st) (by omega)
    unfold barOrd at hb
    rw [hb, hc.sync st hst, hti]
    obtain ⟨site, i, tt, aw, a, o'⟩ := d
    simp only at hs ⊢
    subst hs
    simp [Correction.syncPos]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrOut =====
/-! # The correction warps' shared-memory accesses

A correction thread reads shared memory only at its loads of a statistics word (`ldA st`, `ldL st`:
four bytes of its row's word of stage `st`, `corr_rd`) and writes it only at its staging stores
(`fst`: four bytes of its row's lines of the stage's staging buffer, `corr_wr`). The loads follow
one more sync of the stage's statistics barrier than credits of the stage (`Counts.sync`,
`Counts.credit`); the writes of an item follow one more successful poll of the stage's free
barrier than staged arrivals of the stage (`Counts.oFree`, `Counts.staged`), and the stage's
proxy fence follows them before its staged arrival. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A staging write lies in its row's line of half `j / 4` of its stage. -/
theorem fst_inLine {g : Nat} (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) {a : Acc}
    (hl : a.loc = ⟨.shared, ctaOf L g, Correction.stage L g st.val (2 * (j.val % 4) + h.val) +
        16384 * (j.val / 4) + 4 * el.val⟩) (hs : a.size = 4) :
    InLine L (ctaOf L g) st.val (j.val / 4) (rowOf L g) a := by
  have hx : Correction.lnOf L g % 8 ^^^ (2 * (j.val % 4) + h.val) < 2 ^ 3 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  have hk : Correction.kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hrow : rowOf L g = 32 * Correction.kOf L g + Correction.lnOf L g := by
    simp only [rowOf, Correction.kOf, Correction.lnOf, Correction.tidOf]; omega
  simp only [InLine, lineBase, hl, hs, hrow]
  unfold Correction.stage
  simp only [Correction.sb]
  refine ⟨trivial, trivial, by omega, by omega⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A correction thread's read** is its load of its row's statistics word of a stage, after
one more sync of the stage's statistics barrier than credits of the stage. -/
theorem corr_rd {g i pc : Nat} {a : Acc} {bs : List (Option Byte)} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, i) = some ⟨pc, .rd a bs⟩) :
    ∃ (d : Correction.D) (st : Fin 2),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      (d.site = .ldA st ∨ d.site = .ldL st) ∧ CorrLoad L X g i a false st.val := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hc, hi, -, hcode, hf, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  have hkw := corr_kOf hw hw'
  have hT := corr_trips_pos hpre
  have hsize : (∃ st : Fin 2, d.site = .ldA st ∨ d.site = .ldL st) → a.size = 4 := by
    rintro ⟨st, hs | hs⟩ <;> rw [hs] at hcode hf <;> fin_cases st
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard7.code_load_1)
      exact fires_ld_size hf rfl
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard7.code_load_2)
      exact fires_ld_size hf rfl
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard8.code_load_3)
      exact fires_ld_size hf rfl
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard8.code_load_4)
      exact fires_ld_size hf rfl
  have hcl : ∀ st : Nat, st < 2 →
      (arrivals (statsBar L (ctaOf L g) st) ((X.tr g).take i) + 1 =
        barOrd X g i (warpOf L g - 5 + 4 * st) ↔
      (Correction.trips L + 1) * d.i + Correction.creditPos L st d + 1 =
        (Correction.trips L + 1) * d.i + Correction.syncPos L st d) := by
    intro st hst
    rw [corr_barOrd hpre hX ht hw hw' i (by omega),
      show warpOf L g - 5 + 4 * st = Correction.kOf L g + 3 + 4 * st by omega, hc.sync st hst,
      show statsBar L (ctaOf L g) st = Correction.ownLoc L g (240 + 8 * st) by
        simp only [statsBar, Correction.ownLoc, Correction.sb], hc.credit st hst]
  have hbo : ∀ st : Nat, st < 2 → barOrd X g i (warpOf L g - 5 + 4 * st) =
      (kvTiles L + 1) * d.i + Correction.syncPos L st d := by
    intro st hst
    rw [corr_barOrd hpre hX ht hw hw' i (by omega),
      show warpOf L g - 5 + 4 * st = Correction.kOf L g + 3 + 4 * st by omega, hc.sync st hst]
    rfl
  have hloc : ∀ st : Nat, Correction.ownLoc L g (332 + 512 * st + 4 * Correction.rowOf L g) =
      statsWord L (ctaOf L g) st (rowOf L g) := fun st => by
    simp only [Correction.ownLoc, statsWord, Correction.sb, Correction.rowOf, rowOf,
      Correction.tidOf]
  obtain ⟨site, i', tt, aw, aa, o⟩ := d
  cases site
  case ldA st =>
    obtain ⟨ac, bs', hk1, hl⟩ := hk
    injection hk1 with h1 h2
    subst h1 h2
    have htr : tt + 1 < Correction.trips L := hi.trip rfl
    refine ⟨_, st, hσ, hc, hi, .inl rfl, rfl, by rw [hl, hloc], hsize ⟨st, .inl rfl⟩,
      (hcl st.val st.isLt).mpr ?_, i', tt, by unfold kvTiles; exact Nat.lt_of_succ_lt htr, ?_⟩
    · fin_cases st <;> simp [Correction.creditPos, Correction.syncPos] <;> omega
    · rw [hbo st.val st.isLt]
      fin_cases st <;> simp [Correction.syncPos] <;> omega
  case ldL st =>
    obtain ⟨ac, bs', hk1, hl⟩ := hk
    injection hk1 with h1 h2
    subst h1 h2
    refine ⟨_, st, hσ, hc, hi, .inr rfl, rfl, by rw [hl, hloc], hsize ⟨st, .inr rfl⟩,
      (hcl st.val st.isLt).mpr ?_, i', Correction.trips L - 1, ?_, ?_⟩
    · fin_cases st <;> simp [Correction.creditPos, Correction.syncPos] <;> omega
    · unfold kvTiles; exact Nat.sub_lt hT Nat.one_pos
    · rw [hbo st.val st.isLt]
      have hk : kvTiles L = Correction.trips L := rfl
      fin_cases st <;> simp [Correction.syncPos, hk] <;> omega
  all_goals exfalso
  all_goals simp at hk

/-- **A correction thread's write** is a staging store: element `el` of store `h` of final chunk
`j` of stage `st` writes the word `fw d (4 h + el)` at its swizzled address. -/
theorem corr_wr {g i pc : Nat} {a : Acc} {bs : List Byte} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) :
    ∃ (d : Correction.D) (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      d.site = .fst st j h el ∧
      a.loc = ⟨.shared, ctaOf L g, Correction.stage L g st.val (2 * (j.val % 4) + h.val) +
        16384 * (j.val / 4) + 4 * el.val⟩ ∧
      a.size = 4 ∧ bs = (Correction.fw d (4 * h.val + el.val)).toBytes := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  obtain ⟨site, i', tt, aw, aa, o⟩ := d
  cases site <;> simp at hk
  case fst st j h el =>
    obtain ⟨h1, h2, h3⟩ := Correction.fst_write hpre rfl hat hcode hf rfl
    exact ⟨_, st, j, h, el, hσ, hc, hi, rfl, h1, h2, h3⟩


/-- **`FloatFacts.corr_rd`**: every `ld.shared` of a correction thread loads its row's statistics
word of a stage. -/
theorem FloatFacts_corr_rd {g i pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (_hg : g < L.threads) (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, i) = some ⟨pc, .rd a bs⟩) : ∃ st < 2, CorrLoad L X g i a false st := by
  obtain ⟨-, st, -, -, -, -, hl⟩ := corr_rd hpre hX ht hw hw' he
  exact ⟨st.val, st.isLt, hl⟩

/-- **`StatsFacts.stats_access`, correction part**: an access of a statistics byte by a correction
thread is its load of its row's statistics word of a stage. -/
theorem Facts.Corr.stats_access {g i : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hacc : X.Access (g, i) a w) (hcov : a.Covers l)
    (hin : InStatsArea L l) :
    (warpOf L g < 8 ∧ SoftStore L X g i a w) ∨
      (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ ∃ st < 2, CorrLoad L X g i a w st) := by
  rcases hacc with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨_, _, pc, he⟩
  rotate_right
  · exact (TmemFacts_no_rmw hX he).elim
  · obtain ⟨-, st, -, -, -, -, hl⟩ := corr_rd hpre hX ht hw hw' he
    exact .inr ⟨hw, hw', st.val, st.isLt, hl⟩
  · exfalso
    obtain ⟨-, st, j, h, el, -, -, -, -, hl, hs, -⟩ := corr_wr hpre hX ht hw hw' he
    have hline := fst_inLine st j h el hl hs
    obtain ⟨-, -, h1, -⟩ := hline
    obtain ⟨-, -, h3, -⟩ := hcov
    obtain ⟨-, -, h5⟩ := hin
    simp only [lineBase] at h1
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrCross =====
/-! # The correction warps' parts of the cross-warp premises

From the correction thread's reads (its statistics words, below `+1356`), its writes (its rows'
staging lines, from `+3072` to below `+68608`), its arrivals (the statistics credits, the staged
barriers, the leader's P-ready barriers) and its polls (the O-full and free barriers of its CTA):

* every access of a correction thread lies below `+68608` (`Cross.lowAccessLow_corr`) and none
  covers the base word `+328 … +331` (`Cross.baseFree_corr`);
* every arrival and poll of a correction thread names a table barrier that is not spare, of a
  CTA of the thread's pair (`Cross.syncNamed_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The footprint of a correction thread's access: a statistics word or a staging line. -/
theorem corr_access_range {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (h : X.Access (g, k) a w) (hc : a.Covers l) :
    (L.sharedBase + 332 ≤ l.addr ∧ l.addr < L.sharedBase + 1356) ∨
      (L.sharedBase + 3072 ≤ l.addr ∧ l.addr < L.sharedBase + 68608) := by
  have hr : rowOf L g < 128 := rowOf_lt L g
  obtain ⟨-, -, h1, h2⟩ := hc
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨_, _, pc, he⟩
  rotate_right
  · exact (TmemFacts_no_rmw hX he).elim
  · obtain ⟨-, st, -, -, -, -, -, hl, hs, -⟩ := corr_rd hpre hX ht hw hw' he
    rw [hl] at h1 h2
    rw [hs] at h2
    simp only [statsWord] at h1 h2
    have := st.isLt
    left; constructor <;> omega
  · obtain ⟨-, st, j, hh, el, -, -, -, -, hl, hs, -⟩ := corr_wr hpre hX ht hw hw' he
    obtain ⟨-, -, h3, h4⟩ := fst_inLine st j hh el hl hs
    simp only [lineBase] at h3 h4
    have := st.isLt
    have := j.isLt
    right; constructor <;> omega

/-- **`LowAccessLow`, correction part.** -/
theorem lowAccessLow_corr {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (h : X.Access (g, k) a w) (hc : a.Covers l) :
    l.addr < L.sharedBase + 68608 := by
  rcases corr_access_range hpre hX ht hw hw' h hc with h' | h' <;> omega

/-- **`BaseFree`, correction part.** -/
theorem baseFree_corr {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (h : X.Access (g, k) a w) (hc : a.Covers l)
    (h1 : L.sharedBase + 328 ≤ l.addr) (h2 : l.addr < L.sharedBase + 332) : False := by
  rcases corr_access_range hpre hX ht hw hw' h hc with h' | h' <;> omega

/-- **`SyncNamed`, correction part.** -/
theorem syncNamed_corr {g k pc : Nat} {m : Loc} {kd : Kind} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, k) = some ⟨pc, kd⟩)
    (hk : (∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨ (∃ p ok acq sc, kd = .wait m p ok acq sc)) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧ ∀ i st, b ≠ .spare i st := by
  rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
  · obtain ⟨-, -, d, -, -, -, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
    rcases hs with ⟨a, -, rfl⟩ | ⟨st, -, rfl⟩ | ⟨st, -, rfl⟩
    · exact ⟨.stats ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩, ctaOf L g, rfl, rfl, by simp⟩
    · exact ⟨.oStaged st, ctaOf L g, rfl, rfl, by simp⟩
    · exact ⟨.pReady st, 2 * (ctaOf L g / 2), rfl, by omega, by simp⟩
  · obtain ⟨d, -, -, -, -, hs⟩ := corr_wait hpre hX ht hw hw' he
    rcases hs with ⟨st, -, rfl, -⟩ | ⟨st, -, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨.oFull st, ctaOf L g, rfl, rfl, by simp⟩
    · exact ⟨.oFree st, ctaOf L g, rfl, rfl, by simp⟩
    · exact ⟨.oFree 1, ctaOf L g, rfl, rfl, by simp⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsCorrSwizzle =====
/-! # The staging slots and the correction's staging addresses

Slot `(x, y, k)` of half `hh` of stage `st` reads byte `k` of element `x` of row `y` through the
128-byte swizzle: with a 1024-aligned shared base its address is the row's line
`3072 + 32768 st + 16384 hh + 128 y` plus the 16-byte chunk `x / 8` exchanged by `y % 8`, plus
`(2 x + k) % 16` (`stageLoc_addr`). The correction thread of row `32 k + ln` writes chunk `c` of
its line at `16 (ln % 8 ^^^ c)` (`Correction.stage`), the same swizzle. The words it writes are
packed half-precision pairs (`fw`): when the chunk's values and the row sum `l` are numbers,
byte `b` of word `q` is byte `b % 2` of the product of value `2 q + b / 2` of the chunk with
`1 / l'` (`fw_byte`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The address of a staging slot.** -/
theorem stageLoc_addr {L : Launch} (hsb : L.sharedBase % 1024 = 0) (c st hh x y k : Nat)
    (hx : x < 64) (hk : k < 2) :
    (stageLoc L c st hh x y k).addr = L.sharedBase + (3072 + 32768 * st + 16384 * hh) + 128 * y +
      16 * (x / 8 ^^^ y % 8) + (2 * x + k) % 16 := by
  have h1 : (y * 128 + x * 2 + k) / 128 = y := by omega
  have h2 : (y * 128 + x * 2 + k) / 16 % 8 = x / 8 := by omega
  have h3 : (y * 128 + x * 2 + k) % 16 = (2 * x + k) % 16 := by omega
  have h4 : ((L.sharedBase + (3072 + 32768 * st + 16384 * hh)) / 128 + y) % 8 = y % 8 := by
    omega
  simp only [stageLoc, TensorTile.sharedByte, TensorTile.linearByte, TensorTile.rowBytes,
    TensorTile.count, TensorTile.step, oBox, TensorTile.swizzleWidth, TensorSwizzle.offset,
    TensorSwizzle.chunk, TensorSwizzle.mask, TensorSwizzle.sectors, stageBase,
    BitVec.toNat_xor, BitVec.toNat_ofNat]
  have hm : max (64 * 2) 128 = 128 := rfl
  simp only [Matrix.cons_val_zero, ite_self, Nat.add_sub_cancel, Nat.div_one, hm]
  rw [h1, h3, h4]
  rw [show (y * 128 + x * 2 + k) / 16 % 2 ^ 3 = x / 8 by
    rw [show (2 : Nat) ^ 3 = 8 from rfl]; exact h2]
  rw [Nat.mod_eq_of_lt (show y % 8 < 2 ^ 3 by omega)]
  omega

/-- A word read back from its own bytes. -/
theorem rebuild_f32 (l : ℝ) :
    rebuild 3 ((Value.float .f32 l).toBytes.map some) = .ok (.float .f32 l) := by
  simp [rebuild, Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.range_succ,
    pure, Except.pure]

theorem split_join_l {x y : Value} {o : ℝ} (hx : x = .float .f32 o) :
    splitValue 64 (joinValue x y) = (x, y) := by
  subst hx; cases y <;> simp [joinValue, splitValue]

/-- A canonical factor word packed with itself splits into two copies of itself. -/
theorem rcPair_split {d : Correction.D} {x : ℝ} (h : F32Val d.aw x) :
    splitValue 64 (Correction.rcPair d) = (d.aw, d.aw) := by
  rcases h.1 with hv | ⟨b, hb, hlt⟩
  · rw [Correction.rcPair, hv]; simp [joinValue, splitValue]
  · rw [Correction.rcPair, hb]; exact split_join_bits hlt

/-- **A packed product of numbers** (`mul.rn.f32x2`) is the pair of the exact products. -/
theorem Correction.mulE_fin2 {w c : Value} {x0 x1 y0 y1 : ℝ}
    (hx0 : valFloat .f32 (splitValue 64 w).1 = .ok x0)
    (hx1 : valFloat .f32 (splitValue 64 w).2 = .ok x1)
    (hy0 : valFloat .f32 (splitValue 64 c).1 = .ok y0)
    (hy1 : valFloat .f32 (splitValue 64 c).2 = .ok y1) :
    Correction.mulE w c = .ok (.pair (.float .f32 (x0 * y0)) (.float .f32 (x1 * y1))) := by
  simp only [Correction.mulE, PTX.V5.Step.idealOr, PTX.V5.Step.idealPair, PTX.V5.Step.readPairV,
    PTX.V5.Step.readEReal_of_valFloat hx0, PTX.V5.Step.readEReal_of_valFloat hx1,
    PTX.V5.Step.readEReal_of_valFloat hy0, PTX.V5.Step.readEReal_of_valFloat hy1,
    Assumption.bindRead, PTX.V5.Step.mulEReal_coe, erealValue_coe, pure, Except.pure,
    Option.getD_some]

/-- On a number `x` the reciprocal is the exact `1 / x'` (`x' = x`, or `1` if `x = 0`). -/
theorem Correction.recipE_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    Correction.recipE v = .ok (fl (1 / (if x = 0 then 1 else x))) := by
  have hs : Correction.setpE .ne v Correction.zero32 = .ok (decide (x ≠ 0)) := by
    simp only [Correction.setpE, Correction.idealSetp, PTX.V5.Step.readEReal_of_valFloat hx,
      PTX.V5.Step.readEReal_of_valFloat Softmax.valFloat_zero, Assumption.bindRead, pure,
      Except.pure, Correction.zero32]
    simp [Assumption.erealCompare]
  have hr : ∀ (w : Value) (y : ℝ), valFloat .f32 w = .ok y → y ≠ 0 →
      Correction.rcpE w = .ok (fl (1 / y)) := fun w y hy h0 => by
    simp only [Correction.rcpE, Correction.rcpVal, PTX.V5.Step.readEReal_of_valFloat hy,
      Assumption.bindRead, EReal.coe_ne_top, EReal.coe_ne_bot, or_self, ↓reduceIte,
      EReal.toReal_coe, h0, pure, Except.pure]
    rfl
  by_cases h0 : x = 0
  · simp only [Correction.recipE, hs, h0, ne_eq, not_true_eq_false, decide_false, bind,
      Except.bind, Bool.false_eq_true, ↓reduceIte]
    exact hr _ 1 Softmax.valFloat_one one_ne_zero
  · simp only [Correction.recipE, hs, h0, ne_eq, not_false_eq_true, decide_true, bind,
      Except.bind, ↓reduceIte]
    exact hr v x hx h0

theorem Correction.recipV_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    Correction.recipV v = fl (1 / (if x = 0 then 1 else x)) :=
  okVal_of_ok (Correction.recipE_fin hx)

/-- **The product of pair `q` of a rescaled chunk** on numbers: values `2 q` and `2 q + 1` of the
chunk times a canonical factor word reading as `α`. -/
theorem prodV_rc (d : Correction.D) (q : Nat) {x y α : ℝ}
    (hx : d.o.getD (2 * q) (b32 0) = .float .f32 x)
    (hy : d.o.getD (2 * q + 1) (b32 0) = .float .f32 y) (ha : F32Val d.aw α) :
    Correction.prodV d.o (Correction.rcPair d) q =
      .pair (.float .f32 (x * α)) (.float .f32 (y * α)) := by
  have hrc := rcPair_split ha
  have hw : splitValue 64 (joinValue (d.o.getD (2 * q) (b32 0)) (d.o.getD (2 * q + 1) (b32 0))) =
      (.float .f32 x, .float .f32 y) := by
    rw [hx, hy]; exact split_join_l rfl
  unfold Correction.prodV
  exact okVal_of_ok (Correction.mulE_fin2 (by rw [hw]; exact valFloat_fl x)
    (by rw [hw]; exact valFloat_fl y) (by rw [hrc]; exact ha.2) (by rw [hrc]; exact ha.2))

/-- On a number `l`, the pair the final normalization multiplies with is `1 / l'` twice. -/
theorem split_fcPair (d : Correction.D) {l : ℝ} (hl : valFloat .f32 d.aw = .ok l) :
    splitValue 64 (Correction.fcPair d) =
      (fl (1 / if l = 0 then 1 else l), fl (1 / if l = 0 then 1 else l)) := by
  rw [Correction.fcPair, Correction.recipV_fin hl]
  exact split_join_l rfl

/-- **Word `q` of the normalized chunk** on numbers: the pair of the half-precision products of
values `2 q` and `2 q + 1` with `1 / l'`. -/
theorem fw_eq (d : Correction.D) (q : Nat) {x y l : ℝ}
    (hx : d.o.getD (2 * q) (b32 0) = .float .f32 x)
    (hy : d.o.getD (2 * q + 1) (b32 0) = .float .f32 y) (hl : valFloat .f32 d.aw = .ok l) :
    Correction.fw d q = .pair (.float .f16 (x * (1 / if l = 0 then 1 else l)))
      (.float .f16 (y * (1 / if l = 0 then 1 else l))) := by
  have hc := split_fcPair d hl
  have hw : splitValue 64 (joinValue (d.o.getD (2 * q) (b32 0)) (d.o.getD (2 * q + 1) (b32 0))) =
      (.float .f32 x, .float .f32 y) := by
    rw [hx, hy]; exact split_join_l rfl
  have hm := Correction.mulE_fin2
    (w := joinValue (d.o.getD (2 * q) (b32 0)) (d.o.getD (2 * q + 1) (b32 0)))
    (c := Correction.fcPair d)
    (by rw [hw]; exact valFloat_fl x) (by rw [hw]; exact valFloat_fl y)
    (by rw [hc]; exact valFloat_fl _) (by rw [hc]; exact valFloat_fl _)
  have hp : Correction.prodV d.o (Correction.fcPair d) q = .pair
      (.float .f32 (x * (1 / if l = 0 then 1 else l)))
      (.float .f32 (y * (1 / if l = 0 then 1 else l))) := by
    unfold Correction.prodV
    exact okVal_of_ok hm
  rw [Correction.fw, hp]
  simp only [splitValue]
  rw [cvtPairV_of_valFloat (va := .float .f32 _) (vb := .float .f32 _) (valFloat_fl _)
    (valFloat_fl _), half_of (v := .float .f32 _) (valFloat_fl _),
    half_of (v := .float .f32 _) (valFloat_fl _)]

/-- **Byte `b` of a word of the normalized chunk**, on numbers: byte `b % 2` of the product of
value `2 q + b / 2` of the chunk with `1 / l'`. -/
theorem fw_byte (d : Correction.D) (q b : Nat) (hb : b < 4) {x y l o : ℝ}
    (hx : d.o.getD (2 * q) (b32 0) = .float .f32 x)
    (hy : d.o.getD (2 * q + 1) (b32 0) = .float .f32 y) (hl : valFloat .f32 d.aw = .ok l)
    (ho : d.o.getD (2 * q + b / 2) (b32 0) = .float .f32 o) :
    (Correction.fw d q).toBytes[b]? =
      some ((Value.float .f16 (o * (1 / if l = 0 then 1 else l))).byteAt (b % 2)) := by
  rw [fw_eq d q hx hy hl]
  interval_cases b
  · simp only [Nat.reduceDiv, Nat.add_zero, hx, Value.float.injEq, true_and] at ho
    subst ho
    simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes]
  · simp only [Nat.reduceDiv, Nat.add_zero, hx, Value.float.injEq, true_and] at ho
    subst ho
    simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes]
  · simp only [Nat.reduceDiv, hy, Value.float.injEq, true_and] at ho
    subst ho
    simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes]
  · simp only [Nat.reduceDiv, hy, Value.float.injEq, true_and] at ho
    subst ho
    simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrTc =====
/-! # The correction warps' Tensor Memory loads and the routes of their credits

A correction thread's `tcgen05.ld` is a rescale load (`rld st j`) or a final load (`fld st j`)
of sixteen columns `256 + 128 st + 16 j …` of its warp's lanes, its `tcgen05.st` a rescale store
(`rst st j`) of the same sixteen columns (`corr_tld`, `corr_tst`). The P-ready arrivals of stage
`st` number the credits: the first one, one per loop trip after the stage's rescale, one per item
after its final part (`Counts.free`). A rescale of trip `t` of item `I` follows the stage's
statistics sync of ordinal `(n + 1) I + 1 + t` (`Counts.sync`), a final part of item `I` its
`I + 1`-th successful O-full poll of the stage (`Counts.oFull`); the routes `CorrSync` and
`CorrFinal` name those events (`exists_nthEv`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The instruction at `pc` is a `tcgen05.st` of `n` sources. -/
@[expose] def tcStLen (pc n : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcSt _ ss⟩ => ss.length == n
  | _ => false

theorem tcStLen_spec {pc n : Nat} (h : tcStLen pc n = true) :
    ∃ ta ss, kernel.code[pc]? = some ⟨none, .tcSt ta ss⟩ ∧ ss.length = n := by
  unfold tcStLen at h
  split at h
  · rename_i ta ss hc
    exact ⟨ta, ss, hc, by simpa using h⟩
  · cases h

/-- The instruction at `pc` is a `tcgen05.ld` of `n` destinations. -/
@[expose] def tcLdLen (pc n : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcLd ds _ .s32x32b _⟩ => ds.length == n
  | _ => false

theorem tcLdLen_spec {pc n : Nat} (h : tcLdLen pc n = true) :
    ∃ ds ta red, kernel.code[pc]? = some ⟨none, .tcLd ds ta .s32x32b red⟩ ∧ ds.length = n := by
  unfold tcLdLen at h
  split at h
  · rename_i ds ta red hc
    exact ⟨ds, ta, red, hc, by simpa using h⟩
  · cases h

theorem rld_len (st : Fin 2) (j : Fin 8) : tcLdLen (Correction.Site.rld st j).pc 16 = true := by
  revert st j
  decide +kernel

theorem fld_len (st : Fin 2) (j : Fin 8) : tcLdLen (Correction.Site.fld st j).pc 16 = true := by
  revert st j
  decide +kernel

theorem rst_len (st : Fin 2) (j : Fin 8) : tcStLen (Correction.Site.rst st j).pc 16 = true := by
  revert st j
  decide +kernel

/-- The column of a cell at Tensor Memory address `tmem L g col`, word `p`. -/
theorem tmem_column (L : Launch) (g h col p : Nat) (hc : col < 512) :
    (tcDataCell32 L h (Correction.tmem L g col) p).column = col + p := by
  simp only [tcDataCell32, Correction.tmem]
  omega


/-- Stage `st`'s P-ready barrier of the pair's leader is the correction's leader barrier. -/
theorem pReadyBar_lead (L : Launch) (g st : Nat) :
    pReadyBar L (leadCta (ctaOf L g)) st = Correction.leadLoc L g (144 + 8 * st) := by
  simp only [pReadyBar, leadCta, Correction.leadLoc, Correction.sb, Nat.mul_comm]

theorem oFullBar_own (L : Launch) (g st : Nat) :
    oFullBar L (ctaOf L g) st = Correction.ownLoc L g (192 + 8 * st) := by
  simp only [oFullBar, Correction.ownLoc, Correction.sb]

theorem kvTiles_eq (L : Launch) : kvTiles L = Correction.trips L := rfl

/-- The statistics sync of stage `st` with `c` earlier ones, when there are more than `c`. -/
theorem corr_sync_nth {g i c : Nat} (st : Nat) (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (h : c + 1 ≤ barEvents (Correction.kOf L g + 3 + 4 * st) 64 .sync ((X.tr g).take i)) :
    ∃ y pc, y < i ∧
      X.get (g, y) = some ⟨pc, .bar (statsId st (warpOf L g - 8)) (some 64) .sync⟩ ∧
      barEvents (Correction.kOf L g + 3 + 4 * st) 64 .sync ((X.tr g).take y) = c := by
  obtain ⟨y, e, hy, he, hp, hc⟩ := exists_nthEv (X := X) (g := g) h
  refine ⟨y, e.pc, hy, ?_, hc⟩
  have hkw := corr_kOf hw hw'
  obtain ⟨epc, k⟩ := e
  cases k <;> simp only [barIs, Bool.false_eq_true] at hp
  rename_i id cnt m
  cases cnt <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  rw [he]
  simp only [statsId, Option.some.injEq, Event.mk.injEq, Kind.bar.injEq, and_true, true_and]
  omega

/-- The successful poll of `m` with `c` earlier ones, when there are more than `c`. -/
theorem okPoll_nth {g i c : Nat} {m : Loc} (h : c + 1 ≤ okPolls m ((X.tr g).take i)) :
    ∃ j pc p acq sc, j < i ∧ X.get (g, j) = some ⟨pc, .wait m p true acq sc⟩ ∧
      okPolls m ((X.tr g).take j) = c := by
  obtain ⟨j, e, hj, he, hp, hc⟩ := exists_nthEv (X := X) (g := g) (p := okPoll m) h
  obtain ⟨epc, k⟩ := e
  cases k <;> simp only [okPoll, sourceWaitSuccess, Bool.false_eq_true] at hp
  rename_i m' p ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hp
  subst hp
  exact ⟨j, epc, p, acq, sc, hj, he, hc⟩

/-- Two credits of loop trips are equal only for one item and one trip. -/
theorem trip_credit_inj {n a b t t' : Nat} (ht : t + 1 < n) (ht' : t' + 1 < n)
    (h : n * a + (1 + t) = n * b + (1 + t')) : a = b ∧ t = t' := by
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · have := Nat.mul_le_mul_left n (show a + 1 ≤ b by omega)
    rw [Nat.mul_add] at this; omega
  · omega
  · have := Nat.mul_le_mul_left n (show b + 1 ≤ a by omega)
    rw [Nat.mul_add] at this; omega

/-- A credit of a loop trip is not the credit of a final part. -/
theorem trip_credit_ne {n a b t : Nat} (ht : t + 1 < n) : n * a + n ≠ n * b + (1 + t) := by
  intro h
  rcases Nat.lt_or_ge a b with hab | hab
  · have := Nat.mul_le_mul_left n (show a + 1 ≤ b by omega)
    rw [Nat.mul_add] at this; omega
  · have := Nat.mul_le_mul_left n hab
    omega

theorem nzVote_isVote {pc : Nat} (x : Event) (h : Correction.nzVote pc x = true) :
    Correction.isVoteAt pc x = true := by
  obtain ⟨epc, k⟩ := x
  cases k <;> simp_all [Correction.nzVote, Correction.isVoteAt]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A correction thread's `tcgen05.ld`** loads sixteen columns of one stage's accumulator, at a
rescale load or a final load. -/
theorem corr_tld {g i pc a : Nat} {vals : List Value} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, i) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    ∃ (d : Correction.D) (st : Fin 2) (j : Fin 8),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      (d.site = .rld st j ∨ d.site = .fld st j) ∧
      a = Correction.tmem L g (256 + 128 * st.val + 16 * j.val) ∧ vals.length = 16 := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  cases o with
  | none => exact absurd (fires_none_ends hf) (by simp [EventEnds])
  | some u =>
  have hlen : ∀ (st : Fin 2) (j : Fin 8), (d.site = .rld st j ∨ d.site = .fld st j) →
      vals.length = 16 := by
    intro st j hs
    obtain ⟨ds, ta, red, hcs, hl⟩ := tcLdLen_spec (show tcLdLen d.site.pc 16 = true by
      rcases hs with hs | hs <;> rw [hs]
      exacts [rld_len st j, fld_len st j])
    obtain rfl := Option.some.inj (hcode.symm.trans hcs)
    rw [fires_tcLd_len (fun _ h => by cases h) hf (show (⟨pc, .tc (.ld a vals .s32x32b)⟩ :
      Event).kind = _ from rfl), hl]
  obtain ⟨site, i', tt, aw, aa, o⟩ := d
  cases site
  case rld st j =>
    obtain ⟨vals', hk1⟩ := hk
    injection hk1 with h1
    injection h1 with h2 h3
    exact ⟨_, st, j, hσ, hc, hi, .inl rfl, h2, hlen st j (.inl rfl)⟩
  case fld st j =>
    obtain ⟨vals', hk1⟩ := hk
    injection hk1 with h1
    injection h1 with h2 h3
    exact ⟨_, st, j, hσ, hc, hi, .inr rfl, h2, hlen st j (.inr rfl)⟩
  all_goals exfalso
  all_goals simp at hk

/-- **A correction thread's `tcgen05.st`** stores sixteen columns of one stage's accumulator, at
a rescale store. -/
theorem corr_tst {g i pc a : Nat} {vals : List Value} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, i) = some ⟨pc, .tc (.st a vals .s32x32b)⟩) :
    ∃ (d : Correction.D) (st : Fin 2) (j : Fin 8),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) ∧
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧
      d.site = .rst st j ∧
      a = Correction.tmem L g (256 + 128 * st.val + 16 * j.val) ∧ vals.length = 16 := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  obtain ⟨site, i', tt, aw, aa, o'⟩ := d
  cases site
  case rst st j =>
    obtain ⟨vals', hk1⟩ := hk
    injection hk1 with h1
    injection h1 with h2 h3
    refine ⟨_, st, j, hσ, hc, hi, rfl, h2, ?_⟩
    obtain ⟨ta, ss, hcs, hl⟩ := tcStLen_spec (rst_len st j)
    obtain rfl := Option.some.inj (hcode.symm.trans hcs)
    rw [fires_tcSt_len (fun _ h => by cases h) hf rfl, hl]
  all_goals exfalso
  all_goals simp at hk


/-- **`RouteFacts.corr_p`**: a correction arrival of credit `q` on stage `st`'s P-ready barrier
has `q + 1 ≤ n (I' + 1)` with `I'` its O-full polls of the stage, and is the first, a rescale's
(after its sync of the trip) or a final part's (after its O-full poll of the item). -/
theorem RouteFacts_corr_p {h i pc tx cnt st : Nat} {rel : Bool} {sc : MbarScope}
    (_hh : h < L.threads) (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12) (hst : st < 2)
    (he : X.get (h, i) = some ⟨pc, .arrive (pReadyBar L (leadCta (ctaOf L h)) st) tx cnt rel sc⟩) :
    pArr L X h st i + 1 ≤
        kvTiles L * (okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take i) + 1) ∧
      (pArr L X h st i = 0 ∨ CorrSync L X h st i (pArr L X h st i + 1) ∨
        CorrFinal L X h st i (pArr L X h st i)) := by
  obtain ⟨-, -, d, -, hc, hi, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
  have hT := corr_trips_pos hpre
  have hkw := corr_kOf hw hw'
  have hpa : pArr L X h st i = Correction.trips L * d.i + Correction.freePos L st d := by
    rw [pArr, pReadyBar_lead]; exact hc.free st hst
  have hof : okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take i) =
      d.i + Correction.oPos st d := by
    rw [oFullBar_own]; exact hc.oFull st hst
  rw [kvTiles_eq, hof]
  rcases hs with ⟨a, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', hsd, hm⟩
  · simp only [Correction.ownLoc, pReadyBar, leadCta, Correction.sb, Loc.mk.injEq] at hm; omega
  · simp only [Correction.ownLoc, pReadyBar, leadCta, Correction.sb, Loc.mk.injEq] at hm; omega
  rw [pReadyBar_lead] at hm
  simp only [Correction.leadLoc, Loc.mk.injEq] at hm
  obtain rfl : st = st'.val := by omega
  have htr := hi.trip
  have hst0 := hi.start
  have hsy := hc.sync st'.val st'.isLt
  have hoff := hc.oFull st'.val st'.isLt
  rw [← oFullBar_own] at hoff
  rcases hsd with hsd | ⟨b, hsd⟩
  · -- the first arrival
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hsd hst0 hpa ⊢
    subst hsd
    obtain rfl := hst0 (.inr (.inr ⟨st', rfl⟩))
    refine ⟨?_, .inl ?_⟩ <;> rw [hpa] <;> fin_cases st' <;>
      simp [Correction.freePos, Correction.oPos] <;> omega
  obtain ⟨site, i', tt, aw, aa, o⟩ := d
  simp only at hsd htr hpa hsy hoff ⊢
  subst hsd
  cases b
  · -- a rescale's: after the stage's sync of the trip
    have ht1 := htr (by fin_cases st' <;> rfl)
    have hsy' : (Correction.trips L + 1) * i' + (1 + tt) + 1 ≤
        barEvents (Correction.kOf L h + 3 + 4 * st'.val) 64 .sync ((X.tr h).take i) := by
      rw [hsy]; fin_cases st' <;> simp [Correction.syncPos]
    obtain ⟨y, pcy, hy, hey, hcy⟩ := corr_sync_nth st'.val hw hw' hsy'
    refine ⟨?_, .inr (.inl ⟨y, pcy, hy, hey, ?_⟩)⟩
    · rw [hpa]; fin_cases st' <;> simp [Correction.freePos, Correction.oPos] <;> nlinarith
    · have hid : statsId st'.val (warpOf L h - 8) = Correction.kOf L h + 3 + 4 * st'.val := by
        simp only [statsId]; omega
      rw [hid, corr_barOrd hpre hX ht hw hw' y (by omega), hcy, hpa, genTiles, ← kvTiles_eq,
        kvTiles_eq]
      have hdiv : ((Correction.trips L + 1) * i' + (1 + tt)) / (Correction.trips L + 1) = i' := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        simp
      have hmod : ((Correction.trips L + 1) * i' + (1 + tt)) % (Correction.trips L + 1) =
          1 + tt := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      fin_cases st' <;> simp [Correction.freePos] <;> omega
  · -- a final part's: after the stage's O-full poll of the item
    have hof' : i' + 1 ≤ okPolls (oFullBar L (ctaOf L h) st'.val) ((X.tr h).take i) := by
      rw [hoff]; fin_cases st' <;> simp [Correction.oPos]
    obtain ⟨j, pcj, p, acq, sc', hj, hej, hcj⟩ := okPoll_nth hof'
    refine ⟨?_, .inr (.inr ⟨j, pcj, p, acq, sc', hj, hej, ?_⟩)⟩
    · rw [hpa]; fin_cases st' <;> simp [Correction.freePos, Correction.oPos] <;> nlinarith
    · rw [hcj, hpa, kvTiles_eq]; fin_cases st' <;> simp [Correction.freePos] <;> nlinarith


/-- A rescale event of trip `t` of stage `st` follows the stage's sync of the trip. -/
theorem corr_sync_route {h i : Nat} {d : Correction.D} (st : Nat) (hst : st < 2)
    (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12)
    (hc : Correction.Counts L h d ((X.tr h).take i)) (ht1 : d.t + 1 < Correction.trips L)
    (hsp : Correction.syncPos L st d = 2 + d.t) (hfp : Correction.freePos L st d = 1 + d.t) :
    CorrSync L X h st i (pArr L X h st i + 1) := by
  have hkw := corr_kOf hw hw'
  have hpa : pArr L X h st i = Correction.trips L * d.i + Correction.freePos L st d := by
    rw [pArr, pReadyBar_lead]; exact hc.free st hst
  have hsy' : (Correction.trips L + 1) * d.i + (1 + d.t) + 1 ≤
      barEvents (Correction.kOf L h + 3 + 4 * st) 64 .sync ((X.tr h).take i) := by
    rw [hc.sync st hst, hsp]; omega
  obtain ⟨y, pcy, hy, hey, hcy⟩ := corr_sync_nth st hw hw' hsy'
  refine ⟨y, pcy, hy, hey, ?_⟩
  have hid : statsId st (warpOf L h - 8) = Correction.kOf L h + 3 + 4 * st := by
    simp only [statsId]; omega
  rw [hid, corr_barOrd hpre hX ht hw hw' y (by omega), hcy, hpa, genTiles, kvTiles_eq]
  have hdiv : ((Correction.trips L + 1) * d.i + (1 + d.t)) / (Correction.trips L + 1) = d.i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  have hmod : ((Correction.trips L + 1) * d.i + (1 + d.t)) % (Correction.trips L + 1) =
      1 + d.t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod, hfp]
  omega

omit hpre hX ht in
/-- A final-part event of stage `st` follows the stage's O-full poll of the item. -/
theorem corr_final_route {h i : Nat} {d : Correction.D} (st : Nat) (hst : st < 2)
    (hc : Correction.Counts L h d ((X.tr h).take i)) (hop : Correction.oPos st d = 1)
    (hfp : Correction.freePos L st d = Correction.trips L) :
    CorrFinal L X h st i (pArr L X h st i) := by
  have hpa : pArr L X h st i = Correction.trips L * d.i + Correction.freePos L st d := by
    rw [pArr, pReadyBar_lead]; exact hc.free st hst
  have hof : d.i + 1 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take i) := by
    rw [oFullBar_own, hc.oFull st hst, hop]
  obtain ⟨j, pcj, p, acq, sc', hj, hej, hcj⟩ := okPoll_nth hof
  refine ⟨j, pcj, p, acq, sc', hj, hej, ?_⟩
  rw [hcj, hpa, hfp, kvTiles_eq]
  nlinarith

/-- **`RouteFacts.corr_ld`**: a correction load reads sixteen columns of one stage's accumulator,
a rescale's (after its sync of the trip) or a final part's (after its O-full poll of the
item). -/
theorem RouteFacts_corr_ld {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12) (hld : X.TLd (h, i) a vals .s32x32b) :
    ∃ st < 2, 0 < vals.length ∧
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      (CorrSync L X h st i (pArr L X h st i + 1) ∨ CorrFinal L X h st i (pArr L X h st i)) := by
  obtain ⟨pc, he⟩ := hld
  obtain ⟨d, st, j0, -, hc, hi, hs, rfl, hl⟩ := corr_tld hpre hX ht hw hw' he
  refine ⟨st.val, st.isLt, by omega, fun j hj => ?_, ?_⟩
  · rw [hl] at hj
    have hcol := tmem_column L h h (256 + 128 * st.val + 16 * j0.val) j (by omega)
    simp only [InO, hcol]
    omega
  · have htr := hi.trip
    obtain ⟨site, i', tt, aw, aa, o⟩ := d
    simp only at hs htr
    rcases hs with hs | hs <;> subst hs
    · exact .inl (corr_sync_route hpre hX ht st.val st.isLt hw hw' hc
        (htr (by fin_cases st <;> rfl)) (by fin_cases st <;> simp [Correction.syncPos])
        (by fin_cases st <;> simp [Correction.freePos]))
    · exact .inr (corr_final_route st.val st.isLt hc (by fin_cases st <;> simp [Correction.oPos])
        (by fin_cases st <;> simp [Correction.freePos]))


omit hpre hX ht in
/-- The cell of word `p` of a correction load or store fixes its stage and chunk. -/
theorem corr_cell_eq {h : Nat} {s1 s2 : Fin 2} {j1 j2 : Fin 8} {p p' : Nat} (hp : p < 16)
    (hp' : p' < 16)
    (he : tcDataCell32 L h (Correction.tmem L h (256 + 128 * s1.val + 16 * j1.val)) p =
      tcDataCell32 L h (Correction.tmem L h (256 + 128 * s2.val + 16 * j2.val)) p') :
    s1 = s2 ∧ j1 = j2 := by
  have h1 := tmem_column L h h (256 + 128 * s1.val + 16 * j1.val) p (by omega)
  have h2 := tmem_column L h h (256 + 128 * s2.val + 16 * j2.val) p' (by omega)
  rw [he] at h1
  rw [h1] at h2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

omit hpre hX ht in
/-- No nonzero vote of a stage between two events of one rescale of the stage. -/
theorem corr_nzVote_same {h i i' : Nat} {d d' : Correction.D} (st : Nat) (hst : st < 2)
    (hii : i ≤ i') (hc : Correction.Counts L h d ((X.tr h).take i))
    (hc' : Correction.Counts L h d' ((X.tr h).take i')) (hI : d.i = d'.i)
    (hv : Correction.votePos L st d = Correction.votePos L st d') :
    ((X.tr h).take i').countP (Correction.nzVote (Correction.votePc st)) =
      ((X.tr h).take i).countP (Correction.nzVote (Correction.votePc st)) := by
  have hseg := countP_take_sub_le (p := Correction.nzVote (Correction.votePc st))
    (q := Correction.isVoteAt (Correction.votePc st)) (fun x hx => nzVote_isVote x hx) (X.tr h) hii
  have hm := PTX.V5.Core.countP_take_mono (Correction.nzVote (Correction.votePc st)) (X.tr h) hii
  rw [hc.votes st hst, hc'.votes st hst, hI, hv] at hseg
  omega

/-- **`OAccFacts.corr_st_one`**: a correction thread stores each cell once per credit. -/
theorem OAccFacts_corr_st_one {h i i' a a' j j' st : Nat} {vals vals' : List Value}
    (_hh : h < L.threads) (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12)
    (hs : X.TSt (h, i) a vals .s32x32b)
    (hs' : X.TSt (h, i') a' vals' .s32x32b) (hj : j < vals.length) (hj' : j' < vals'.length)
    (hcell : tcDataCell32 L h a j = tcDataCell32 L h a' j') (hin : InO st (tcDataCell32 L h a j))
    (hq : pArr L X h st i = pArr L X h st i') : i = i' := by
  obtain ⟨pc, he⟩ := hs
  obtain ⟨pc', he'⟩ := hs'
  obtain ⟨d, s1, j1, -, hc, hi, hs1, rfl, hl⟩ := corr_tst hpre hX ht hw hw' he
  obtain ⟨d', s2, j2, -, hc', hi', hs2, rfl, hl'⟩ := corr_tst hpre hX ht hw hw' he'
  rw [hl] at hj
  rw [hl'] at hj'
  obtain ⟨rfl, rfl⟩ := corr_cell_eq hj hj' hcell
  have hcol := tmem_column L h h (256 + 128 * s1.val + 16 * j1.val) j (by omega)
  simp only [InO, hcol] at hin
  obtain rfl : st = s1.val := by omega
  have htr := hi.trip
  have htr' := hi'.trip
  obtain ⟨site, I, t, aw, aa, o⟩ := d
  obtain ⟨site', I', t', aw', aa', o'⟩ := d'
  simp only at hs1 hs2 htr htr'
  subst hs1 hs2
  have ht1 := htr (by fin_cases s1 <;> rfl)
  have ht2 := htr' (by fin_cases s1 <;> rfl)
  have hp1 := hc.free s1.val s1.isLt
  have hp2 := hc'.free s1.val s1.isLt
  rw [pArr, pReadyBar_lead, hp1, pArr, pReadyBar_lead, hp2] at hq
  have hf : ∀ (k u : Nat) (ao : List Value) (aw : Value) (aa : ℝ),
      Correction.freePos L s1.val ⟨.rst s1 j1, k, u, aw, aa, ao⟩ = 1 + u := by
    intro k u ao aw aa; fin_cases s1 <;> simp [Correction.freePos]
  rw [hf, hf] at hq
  simp only at hq
  obtain ⟨rfl, rfl⟩ := trip_credit_inj ht1 ht2 hq
  -- two stores of one chunk of one rescale: the stores between them would need another vote
  have key : ∀ {x y : Nat} {dx dy : Correction.D}, x < y →
      dx = ⟨.rst s1 j1, I, t, aw, aa, o⟩ ∨ dx = ⟨.rst s1 j1, I, t, aw', aa', o'⟩ →
      dy = ⟨.rst s1 j1, I, t, aw, aa, o⟩ ∨ dy = ⟨.rst s1 j1, I, t, aw', aa', o'⟩ →
      Correction.Counts L h dx ((X.tr h).take x) →
      Correction.Counts L h dy ((X.tr h).take y) →
      (∃ pcx, X.get (h, x) = some ⟨pcx, .tc (.st (Correction.tmem L h
        (256 + 128 * s1.val + 16 * j1.val)) vals .s32x32b)⟩ ∨ X.get (h, x) = some ⟨pcx, .tc (.st
        (Correction.tmem L h (256 + 128 * s1.val + 16 * j1.val)) vals' .s32x32b)⟩) → False := by
    intro x y dx dy hxy hdx hdy hcx hcy ⟨pcx, hex⟩
    have hsame := corr_nzVote_same s1.val s1.isLt hxy.le hcx hcy
      (by rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> rfl)
      (by rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> rfl)
    have hSx := hcx.tcSt s1.val s1.isLt
    have hSy := hcy.tcSt s1.val s1.isLt
    have hstep : tcStsIn (Correction.oLo L h s1.val) (Correction.oHi L h s1.val)
        ((X.tr h).take (x + 1)) =
        tcStsIn (Correction.oLo L h s1.val) (Correction.oHi L h s1.val) ((X.tr h).take x) + 1 := by
      unfold tcStsIn
      rcases hex with hex | hex <;>
      · rw [PTX.V5.Core.countP_take_succ hex
          (by simp [tcStAt, Correction.oLo, Correction.oHi, Correction.tmem]; omega)]
    have hmono := PTX.V5.Core.countP_take_mono (tcStAt (Correction.oLo L h s1.val)
      (Correction.oHi L h s1.val)) (X.tr h) (show x + 1 ≤ y by omega)
    unfold tcStsIn at hSx hSy hstep
    rw [hsame] at hSy
    have hlx : Correction.stLack s1.val dx = 8 - j1.val := by
      rcases hdx with rfl | rfl <;> simp [Correction.stLack]
    have hly : Correction.stLack s1.val dy = 8 - j1.val := by
      rcases hdy with rfl | rfl <;> simp [Correction.stLack]
    rw [hlx] at hSx
    rw [hly] at hSy
    omega
  rcases Nat.lt_trichotomy i i' with hlt | heq | hlt
  · exact (key hlt (.inl rfl) (.inr rfl) hc hc' ⟨pc, .inl he⟩).elim
  · exact heq
  · exact (key hlt (.inr rfl) (.inl rfl) hc' hc ⟨pc', .inr he'⟩).elim

/-- **`OAccFacts.corr_ld_st`**: a correction thread loads a cell before it stores the cell in
the same credit. -/
theorem OAccFacts_corr_ld_st {h i i' a a' j j' st : Nat} {vals vals' : List Value}
    (_hh : h < L.threads) (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12)
    (hl : X.TLd (h, i) a vals .s32x32b)
    (hs : X.TSt (h, i') a' vals' .s32x32b) (hj : j < vals.length) (hj' : j' < vals'.length)
    (hcell : tcDataCell32 L h a j = tcDataCell32 L h a' j') (hin : InO st (tcDataCell32 L h a j))
    (hq : pArr L X h st i = pArr L X h st i') : i < i' := by
  obtain ⟨pc, he⟩ := hl
  obtain ⟨pc', he'⟩ := hs
  obtain ⟨d, s1, j1, -, hc, hi, hs1, rfl, hl⟩ := corr_tld hpre hX ht hw hw' he
  obtain ⟨d', s2, j2, -, hc', hi', hs2, rfl, hl'⟩ := corr_tst hpre hX ht hw hw' he'
  rw [hl] at hj
  rw [hl'] at hj'
  obtain ⟨rfl, rfl⟩ := corr_cell_eq hj hj' hcell
  have hcol := tmem_column L h h (256 + 128 * s1.val + 16 * j1.val) j (by omega)
  simp only [InO, hcol] at hin
  obtain rfl : st = s1.val := by omega
  have htr := hi.trip
  have htr' := hi'.trip
  obtain ⟨site, I, t, aw, aa, o⟩ := d
  obtain ⟨site', I', t', aw', aa', o'⟩ := d'
  simp only at hs1 hs2 htr htr'
  subst hs2
  have ht2 := htr' (by fin_cases s1 <;> rfl)
  have hp1 := hc.free s1.val s1.isLt
  have hp2 := hc'.free s1.val s1.isLt
  rw [pArr, pReadyBar_lead, hp1, pArr, pReadyBar_lead, hp2] at hq
  have hf2 : Correction.freePos L s1.val ⟨.rst s1 j1, I', t', aw', aa', o'⟩ = 1 + t' := by
    fin_cases s1 <;> simp [Correction.freePos]
  rw [hf2] at hq
  simp only at hq
  rcases hs1 with rfl | rfl
  · have ht1 := htr (by fin_cases s1 <;> rfl)
    have hf1 : Correction.freePos L s1.val ⟨.rld s1 j1, I, t, aw, aa, o⟩ = 1 + t := by
      fin_cases s1 <;> simp [Correction.freePos]
    rw [hf1] at hq
    obtain ⟨rfl, rfl⟩ := trip_credit_inj ht1 ht2 hq
    rcases Nat.lt_trichotomy i i' with hlt | rfl | hlt
    · exact hlt
    · rw [he] at he'; cases he'
    · exfalso
      have hsame := corr_nzVote_same s1.val s1.isLt hlt.le hc' hc rfl
        (by fin_cases s1 <;> simp [Correction.votePos])
      have hLx := hc'.tcLd s1.val s1.isLt
      have hLy := hc.tcLd s1.val s1.isLt
      have hmono := PTX.V5.Core.countP_take_mono (tcLdAt (Correction.oLo L h s1.val)
        (Correction.oHi L h s1.val)) (X.tr h) hlt.le
      unfold tcLdsIn at hLx hLy
      rw [hsame] at hLy
      have h1 : Correction.ldLack s1.val ⟨.rst s1 j1, I, t, aw', aa', o'⟩ = 7 - j1.val := by
        simp [Correction.ldLack]
      have h2 : Correction.ldLack s1.val ⟨.rld s1 j1, I, t, aw, aa, o⟩ = 8 - j1.val := by
        simp [Correction.ldLack]
      have h3 : Correction.finPos s1.val ⟨.rst s1 j1, I, t, aw', aa', o'⟩ = 0 := by
        simp [Correction.finPos]
      have h4 : Correction.finPos s1.val ⟨.rld s1 j1, I, t, aw, aa, o⟩ = 0 := by
        simp [Correction.finPos]
      rw [h1, h3] at hLx
      rw [h2, h4] at hLy
      have := j1.isLt
      simp only at hLx hLy
      omega
  · exfalso
    have hf1 : Correction.freePos L s1.val ⟨.fld s1 j1, I, t, aw, aa, o⟩ = Correction.trips L := by
      fin_cases s1 <;> simp [Correction.freePos]
    rw [hf1] at hq
    exact trip_credit_ne ht2 hq

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrValues =====
/-! # The correction warps' staging values (`CorrValues.final`)

A write covering staging slot `(x, y, k)` of half `hh` of stage `st` is a staging store of the
thread (`corr_wr`): element `el` of store `h` of final chunk `j` of stage `st'`, four bytes at the
thread's row's line of half `j / 4`, chunk `2 (j % 4) + h` exchanged by `lane % 8`. Against the
slot's address (`stageLoc_addr`) the stage, the half and the row agree (`y = rowOf`), the chunk is
`x / 8`, and the slot is byte `b = 2 (x % 8) + k - 4 el` of the word `fw d (4 h + el)`. The
run invariant names the chunk's load (`Counts.finLd`: in the item's final credit, value
`2 q + b / 2` is the one of column `64 hh + x`) and the read of the row sum (`Counts.finSt`,
after the item's last statistics sync of the stage), so, when the loaded values are numbers
(`F32s`, from `Safety.LoadFloats`) and the row sum reads as a number `l`, the byte is byte `k` of
the half-precision product of the value and `1 / l'` (`fw_byte`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem take_get {g n r : Nat} (hr : r < n) : ((X.tr g).take n)[r]? = X.get (g, r) := by
  simp [Execution.get, hr]

theorem take_take_le {g n r : Nat} (hr : r ≤ n) :
    ((X.tr g).take n).take r = (X.tr g).take r := by
  rw [List.take_take, Nat.min_eq_left hr]

theorem xor_cancel_r {a b m : Nat} (h : a ^^^ m = b ^^^ m) : a = b := by
  have h2 : a ^^^ m ^^^ m = b ^^^ m ^^^ m := by rw [h]
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero] at h2

/-- A value of sixteen single-precision floats, by position. -/
theorem f32s_getD {o : List Value} (h : F32s o) {i : Nat} (hi : i < o.length) :
    ∃ x, o.getD i (b32 0) = .float .f32 x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h _ (List.getElem_mem hi)

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`CorrValues.final`**: a write of a staging slot by a correction thread is at the thread's
row, after the item's final load of the slot's column and the load of the row sum, and, when the
loaded values are numbers, writes byte `k` of the half-precision product of the loaded value and
`1 / l'`. -/
theorem CorrValues_final {g n st hh x y k : Nat} {dst : Acc} {bs : List Byte}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hW : X.Writes (g, n) dst bs)
    (hst : st < 2) (hhh : hh < 2) (hx : x < 64) (hy : y < 128) (hk : k < 2)
    (hcov : dst.Covers (stageLoc L (ctaOf L g) st hh x y k)) :
    y = rowOf L g ∧ ∃ i a p r, ∃ vals : List Value, ∃ bl : List (Option Byte), i < n ∧
      X.TLd (g, i) a vals .s32x32b ∧
      pArr L X g st i =
        kvBlocks P * (arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n) + 1) ∧
      p < vals.length ∧ (tcDataCell32 L g a p).column = 256 + 128 * st + (64 * hh + x) ∧
      StatRead L X g st ((kvBlocks P + 1) * arrivals (stagedBar L (ctaOf L g) st)
        ((X.tr g).take n) + kvBlocks P) r bl ∧
      (F32s vals → ∀ o l : ℝ, vals[p]? = some (.float .f32 o) → F32Read bl l →
        wbyte dst bs (stageLoc L (ctaOf L g) st hh x y k) =
          some ((Value.float .f16 (o * (1 / if l = 0 then 1 else l))).byteAt k)) := by
  obtain ⟨pcw, he⟩ := hW
  obtain ⟨d, st', j, h, el, -, hc, -, hs, hloc, hsz, hbs⟩ := corr_wr hpre hX ht hw hw' he
  -- the addresses
  have hsb := hpre.sharedAlignment
  have hS := stageLoc_addr hsb (ctaOf L g) st hh x y k hx hk
  obtain ⟨-, -, hc1, hc2⟩ := hcov
  rw [hloc] at hc1 hc2
  rw [hsz] at hc2
  rw [hS] at hc1 hc2
  have hkk : Correction.kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hln : Correction.lnOf L g < 32 := Nat.mod_lt _ (by decide)
  have hrow : rowOf L g = 32 * Correction.kOf L g + Correction.lnOf L g := by
    simp only [rowOf, Correction.kOf, Correction.lnOf, Correction.tidOf]; omega
  have hu : x / 8 ^^^ y % 8 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
  have hv : Correction.lnOf L g % 8 ^^^ (2 * (j.val % 4) + h.val) < 8 :=
    Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
  simp only at hc1 hc2
  unfold Correction.stage at hc1 hc2
  simp only [Correction.sb] at hc1 hc2
  have hj := j.isLt
  have hel := el.isLt
  have hh2 := h.isLt
  have hst' := st'.isLt
  have e1 : st = st'.val := by omega
  have e2 : hh = j.val / 4 := by omega
  have e3 : y = rowOf L g := by omega
  have e4 : x / 8 ^^^ y % 8 = Correction.lnOf L g % 8 ^^^ (2 * (j.val % 4) + h.val) := by omega
  have e5 : y % 8 = Correction.lnOf L g % 8 := by omega
  rw [e5, Nat.xor_comm (Correction.lnOf L g % 8)] at e4
  have e6 := xor_cancel_r e4
  -- the byte of the word
  set b := (2 * x + k) % 16 - 4 * el.val with hbdef
  have hb4 : b < 4 := by omega
  have hwb : (stageLoc L (ctaOf L g) st hh x y k).addr - dst.loc.addr = b := by
    rw [hS, hloc]; simp only; unfold Correction.stage
    simp only [Correction.sb]; omega
  subst e1 e2
  refine ⟨e3, ?_⟩
  -- the load of the chunk
  have hfc : Correction.finChunk d st' j := by unfold Correction.finChunk; exact .inr ⟨h, el, hs⟩
  obtain ⟨r, hr, pcl, hgl, hcl⟩ := hc.finLd st' j hfc
  rw [List.length_take] at hr
  have hrn : r < n := by omega
  rw [take_get hrn] at hgl
  rw [take_take_le hrn.le] at hcl
  obtain ⟨_, _, _, -, -, -, -, -, hlen⟩ := corr_tld hpre hX ht hw hw' hgl
  -- the read of the row sum
  have hfs : Correction.finStat d st' := by
    unfold Correction.finStat Correction.finRecip; exact .inr (.inr (.inr (.inr (.inr ⟨j, hfc⟩))))
  obtain ⟨r', hr', pcr, ac, bl, hgr, hlr, hvr, hcr⟩ := hc.finSt st' hfs
  rw [List.length_take] at hr'
  have hrn' : r' < n := by omega
  rw [take_get hrn'] at hgr
  rw [take_take_le hrn'.le] at hcr
  obtain ⟨-, str, -, -, -, -, hcl'⟩ := corr_rd hpre hX ht hw hw' hgr
  have hstr : str = st' := by
    obtain ⟨-, hl2, -⟩ := hcl'
    rw [hlr] at hl2
    simp only [Correction.ownLoc, statsWord, Correction.sb, Loc.mk.injEq, Correction.rowOf,
      Correction.tidOf, rowOf] at hl2
    exact Fin.ext (by omega)
  subst hstr
  have hstaged : arrivals (stagedBar L (ctaOf L g) str.val) ((X.tr g).take n) = d.i := by
    have := hc.staged str.val str.isLt
    rw [show stagedBar L (ctaOf L g) str.val = Correction.ownLoc L g (256 + 8 * str.val) by
      simp only [stagedBar, Correction.ownLoc, Correction.sb], this]
    obtain ⟨site, i', t', aw, aa, o⟩ := d
    simp only at hs ⊢
    subst hs
    fin_cases str <;> simp [Correction.stagedPos]
  have hkv := corr_trips_eq hpre
  rw [hstaged]
  set p := 2 * (4 * h.val + el.val) + b / 2 with hpdef
  refine ⟨r, _, p, r', d.o, bl, hrn, ⟨pcl, hgl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pArr, pReadyBar_lead, hcl, ← hkv]; ring
  · rw [hlen]; omega
  · rw [tmem_column L g g _ p (by omega)]; omega
  · refine ⟨pcr, ac, hgr, hcl', ?_⟩
    have hkw := corr_kOf hw hw'
    rw [corr_barOrd hpre hX ht hw hw' r' (by omega),
      show warpOf L g - 5 + 4 * str.val = Correction.kOf L g + 3 + 4 * str.val by omega, hcr, ← hkv]
  · intro hf o l ho hbl
    obtain ⟨v, hv1, hv2⟩ := hbl
    rw [hv1] at hvr
    injection hvr with hvr
    have hl : valFloat .f32 d.aw = .ok l := by rw [← hvr]; exact hv2.2
    have hq8 : 2 * (4 * h.val + el.val) + 1 < d.o.length := by rw [hlen]; omega
    obtain ⟨xv, hxv⟩ := f32s_getD hf (show 2 * (4 * h.val + el.val) < d.o.length by omega)
    obtain ⟨yv, hyv⟩ := f32s_getD hf hq8
    have ho' : d.o.getD (2 * (4 * h.val + el.val) + b / 2) (b32 0) = .float .f32 o := by
      rw [List.getD_eq_getElem?_getD, ← hpdef, ho]; rfl
    rw [wbyte, hwb, hbs, fw_byte d _ b hb4 hxv hyv hl ho']
    congr 2
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrCover =====
/-! # The correction warps' staging writes and their staged arrivals

* A correction thread's write of staging bytes is in its row's line of the stage, after one more
  successful poll of the stage's free barrier than staged arrivals of the stage; the first staged
  arrival of the stage after it follows the stage's proxy fence and the O-free arrival
  (`Counts.fenced`), with no staged arrival between, so every later staged arrival comes after a
  fence that follows the write (`Facts.Corr.staging_access`).
* At its staged arrival of a stage, the thread has written, in the item, every element of the
  stage's sixteen chunks (`Counts.wrote`); the element of byte `off` of the line of half `hh` is
  element `(off % 16) / 4` of store `c % 2` of chunk `4 hh + c / 2`, with `c` the swizzled chunk
  `off / 16 ^^^ lane % 8` (`OutputFacts_corr_cover`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem stagedBar_own (L : Launch) (g st : Nat) :
    stagedBar L (ctaOf L g) st = Correction.ownLoc L g (256 + 8 * st) := by
  simp only [stagedBar, Correction.ownLoc, Correction.sb]

theorem freeBar_own (L : Launch) (g st : Nat) :
    freeBar L (ctaOf L g) st = Correction.ownLoc L g (272 + 8 * st) := by
  simp only [freeBar, Correction.ownLoc, Correction.sb]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`OutputFacts.corr_cover`**: at its staged arrival of a stage, a correction thread has written
every byte of its row's two lines of the stage since its previous staged arrival of the stage. -/
theorem OutputFacts_corr_cover {g x pc tx cnt st : Nat} {rel : Bool} {sc : MbarScope}
    (_hg : g < L.threads) (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hst : st < 2)
    (he : X.get (g, x) = some ⟨pc, .arrive (stagedBar L (ctaOf L g) st) tx cnt rel sc⟩) :
    ∀ hh < 2, ∀ l : Loc, l.space = .shared → l.cta = ctaOf L g →
      lineBase L st hh (rowOf L g) ≤ l.addr → l.addr < lineBase L st hh (rowOf L g) + 128 →
      ∃ i a bs, i < x ∧ X.Writes (g, i) a bs ∧ a.Covers l ∧
        arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take i) =
          arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take x) := by
  intro hh hhh l hsp hct hl1 hl2
  obtain ⟨-, -, d, -, hc, -, -, hs⟩ := corr_arrive hpre hX ht hw hw' he
  rcases hs with ⟨a, -, hm⟩ | ⟨st', hsd, hm⟩ | ⟨st', -, hm⟩
  · simp only [Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega
  rotate_left
  · simp only [Correction.leadLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega
  simp only [Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm
  obtain rfl : st = st'.val := by omega
  -- the element of the byte
  have hkk : Correction.kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hln : Correction.lnOf L g < 32 := Nat.mod_lt _ (by decide)
  have hrow : rowOf L g = 32 * Correction.kOf L g + Correction.lnOf L g := by
    simp only [rowOf, Correction.kOf, Correction.lnOf, Correction.tidOf]; omega
  set off := l.addr - lineBase L st'.val hh (rowOf L g) with hoff
  set c := off / 16 ^^^ Correction.lnOf L g % 8 with hcdef
  have hc8 : c < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
  have hcx : Correction.lnOf L g % 8 ^^^ c = off / 16 := by
    rw [hcdef, Nat.xor_comm (off / 16), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  let j : Fin 8 := ⟨4 * hh + c / 2, by omega⟩
  let h : Fin 2 := ⟨c % 2, by omega⟩
  let el : Fin 4 := ⟨off % 16 / 4, by omega⟩
  have hjc : 2 * (j.val % 4) + h.val = c := by simp only [j, h]; omega
  have hdone : Correction.wDone d st' j h el := by
    simp only [Correction.wDone, hsd]
  obtain ⟨r, hr, pcw, ac, bs, hgw, hloc, hsz, hcnt⟩ := hc.wrote st' j h el hdone
  have hlen : x < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rw [List.length_take] at hr
  have hrx : r < x := by omega
  rw [take_get hrx] at hgw
  rw [take_take_le hrx.le] at hcnt
  refine ⟨r, ac, bs, hrx, ⟨pcw, hgw⟩, ?_, ?_⟩
  · have hxor : Correction.lnOf L g % 8 ^^^ (2 * (j.val % 4) + h.val) = off / 16 := by
      rw [hjc, hcx]
    have hA : (Correction.fstLoc L g st' j h el).addr =
        lineBase L st'.val hh (rowOf L g) + 16 * (off / 16) + 4 * (off % 16 / 4) := by
      show Correction.stage L g st'.val (2 * (j.val % 4) + h.val) + 16384 * (j.val / 4) +
        4 * el.val = _
      unfold Correction.stage
      rw [hxor]
      simp only [Correction.sb, lineBase, hrow, j, el]
      omega
    rw [Acc.Covers, hloc, hsz]
    refine ⟨hsp, hct, ?_, ?_⟩ <;> rw [hA] <;> omega
  · rw [stagedBar_own, hcnt, hc.staged st'.val st'.isLt]
    obtain ⟨site, i', t', aw, aa, o⟩ := d
    simp only at hsd ⊢
    subst hsd
    fin_cases st' <;> simp [Correction.stagedPos]

/-- **`OutputFacts.staging_access`, correction part**: an access of a staging byte by a correction
thread is a write of its row's line of a stage, after one more free poll than staged arrivals of
the stage, and every later staged arrival of the stage follows a fence after the write. -/
theorem Facts.Corr.staging_access {g i : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hacc : X.Access (g, i) a w)
    (hcov : a.Covers l) (hin : InStaging L l) :
    8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ w = true ∧ ∃ st < 2, CorrStage L X g i a st := by
  rcases hacc with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨_, _, pc, he⟩
  rotate_right
  · exact (TmemFacts_no_rmw hX he).elim
  · exfalso
    obtain ⟨_, _, -, -, -, -, -, hl, hs, -⟩ := corr_rd hpre hX ht hw hw' he
    obtain ⟨-, -, h1, h2⟩ := hcov
    rw [hl] at h1 h2
    rw [hs] at h2
    have hr := rowOf_lt L g
    obtain ⟨-, h3, -⟩ := hin
    simp only [statsWord] at h1 h2
    omega
  obtain ⟨d, st, j, h, el, -, hc, -, hs, hloc, hsz, -⟩ := corr_wr hpre hX ht hw hw' he
  refine ⟨hw, hw', rfl, st.val, st.isLt, ⟨j.val / 4, by omega, fst_inLine st j h el hloc hsz⟩,
    ?_, ?_⟩
  · rw [freeBar_own, stagedBar_own, hc.oFree st.val st.isLt, hc.staged st.val st.isLt]
    obtain ⟨site, i', t', aw, aa, o⟩ := d
    simp only at hs ⊢
    subst hs
    fin_cases st <;> simp [Correction.fPos, Correction.stagedPos]
  · intro e pce tx cnt rel sc hie hee
    set m := stagedBar L (ctaOf L g) st.val
    have harr : ∀ es, arrivals m es = es.countP (arrivesOn m) := fun _ => rfl
    set c0 := arrivals m ((X.tr g).take i) with hc0
    have hmono := PTX.V5.Core.countP_take_mono (arrivesOn m) (X.tr g) (show i ≤ e by omega)
    have hsucc := PTX.V5.Core.countP_take_succ (p := arrivesOn m) hee
      (by simp [arrivesOn, sourceArrive])
    obtain ⟨e', ev, he'e, hge', hpe', hce'⟩ :=
      exists_nthEv (X := X) (g := g) (p := arrivesOn m) (n := c0) (k := e + 1)
        (by rw [hc0, harr]; omega)
    -- the first staged arrival after the write
    have hie' : i < e' := by
      by_contra hle
      rcases Nat.lt_or_ge e' i with hlt | hge
      · have h1 := PTX.V5.Core.countP_take_succ (p := arrivesOn m) hge' hpe'
        have h2 := PTX.V5.Core.countP_take_mono (arrivesOn m) (X.tr g) (show e' + 1 ≤ i by omega)
        rw [hc0, harr] at hce'
        omega
      · obtain rfl : e' = i := by omega
        rw [he] at hge'
        injection hge' with hge'
        subst hge'
        simp [arrivesOn, sourceArrive] at hpe'
    obtain ⟨epc, ek⟩ := ev
    have hk : ∃ tx' cnt' rel' sc', ek = .arrive m tx' cnt' rel' sc' := by
      cases ek <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true,
        decide_eq_true_eq] at hpe'
      subst hpe'
      exact ⟨_, _, _, _, rfl⟩
    obtain ⟨tx', cnt', rel', sc', rfl⟩ := hk
    obtain ⟨-, -, d', -, hc', -, -, hs'⟩ := corr_arrive hpre hX ht hw hw' hge'
    rcases hs' with ⟨a0, -, hm⟩ | ⟨st'', hsd, hm⟩ | ⟨st'', -, hm⟩
    · simp only [m, Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega
    rotate_left
    · simp only [m, Correction.leadLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm; omega
    simp only [m, Correction.ownLoc, stagedBar, Correction.sb, Loc.mk.injEq] at hm
    obtain ⟨pcf, pco, relo, sco, hf1, hf2⟩ := (hc'.fenced st'').2 hsd
    have hlen' : e' < (X.tr g).length := (List.getElem?_eq_some_iff.mp hge').1
    simp only [List.length_take, Nat.min_eq_left hlen'.le] at hf1 hf2
    have he2 : 2 ≤ e' := by
      rcases Nat.lt_or_ge e' 2 with hlt | hge
      · interval_cases e'
        · simp at hf1
        · simp only [Nat.sub_self] at hf1 hf2
          rw [hf1] at hf2
          simp at hf2
      · exact hge
    rw [take_get (by omega)] at hf1 hf2
    rw [show e' - 1 = e' - 2 + 1 by omega] at hf2
    refine ⟨e' - 2, pcf, ?_, by omega, hf1, ?_⟩
    · rcases Nat.lt_or_ge i (e' - 2) with hlt | hge
      · exact hlt
      · exfalso
        rcases (show i = e' - 2 ∨ i = e' - 2 + 1 by omega) with rfl | rfl
        · rw [he] at hf1; injection hf1 with hf1; cases hf1
        · rw [he] at hf2; injection hf2 with hf2; cases hf2
    · have h1 := countP_take_succ_false (p := arrivesOn m) hf1 (by simp [arrivesOn, sourceArrive])
      have h2 := countP_take_succ_false (p := arrivesOn m) hf2 (by
        simp only [arrivesOn, sourceArrive, m, Correction.leadLoc, stagedBar, Correction.sb,
          decide_eq_false_iff_not, Loc.mk.injEq, not_and]
        intro _; omega)
      rw [show e' - 2 + 1 + 1 = e' by omega] at h2
      rw [harr]
      omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrStep =====
/-! # The correction warps' states after their named-barrier and `tcgen05` events

The times of the correction sites (`Progress.Time.correction`) follow the role's program order:
after a named-barrier event (the start barrier, a statistics sync, the end barrier) the machine is
at a later state (`Cross.barStepUp_corr`); after a warp-collective `tcgen05` event (a chunk's load,
its implicit wait, a rescale store, the rescale's `wait::st`) it is at a later state, or it has
stopped at a load's wait whose chunk the products reject (`Cross.tcStepUp_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

omit hpre hX ht in
/-- The state after a correction event, from the state before it. -/
theorem corr_succ {g j : Nat} {e : Event} {d : Correction.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.corr d)))) :
    St L X g (j + 1) = (Correction.next L g d e).map (Option.map (.inr ∘ .corr)) := by
  unfold St at hσ ⊢
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

/-- **`BarStepUp`, correction part**: after a named-barrier event a correction thread is at a later
state. -/
theorem Cross.barStepUp_corr {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt m⟩) (hσ : St L X g j = some (some d)) :
    ∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d' := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨dc, t, ins, o, hσ', -, hi, -, -, -, hev⟩
  · cases hk
  have hσ0 : V5.Frame.stateAt (code L) X g j = some (some d) := hσ
  rw [hσ0] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  obtain ⟨-, hk⟩ := hev (by simp)
  have hT := corr_trips_pos hpre
  have hn : Correction.trips L = Work.n L := rfl
  rw [corr_succ he hσ]
  obtain ⟨site, i, tt, aw, a, o'⟩ := dc
  cases site <;> simp at hk
  case bar0 =>
    exact ⟨_, rfl, by simp [stateTime, Progress.Time.correction, Progress.Time.freeT,
      Progress.Time.bar0T]⟩
  case sync st gen =>
    fin_cases st <;> cases gen <;> simp only [Correction.next] <;>
      (try split_ifs) <;>
      exact ⟨_, rfl, by
        simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime,
          Progress.Time.gslot, Progress.Time.bandC, Fin.val_one, Fin.val_zero, Fin.isValue]
        nlinarith⟩
  case barEnd =>
    exact ⟨_, rfl, by simp [stateTime, Progress.Time.correction, Progress.Time.tailTime,
      Progress.Time.slotTime]⟩

/-- **`TcStepUp`, correction part**: after a warp-collective `tcgen05` event a correction thread
is at a later state, or its machine has stopped (at a load's wait whose chunk the products
reject). -/
theorem Cross.tcStepUp_corr {g j k : Nat} {d : ThreadD} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hK : X.TcK (g, j) k) (hσ : St L X g j = some (some d)) :
    (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
      St L X g (j + 1) = none := by
  obtain ⟨⟨e, he, hp⟩, -⟩ := hK
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by rw [h] at hp; cases hp) with
    ⟨p, -, hk⟩ | ⟨dc, t, ins, o, hσ', -, hi, -, -, -, hev⟩
  · obtain ⟨epc, ek⟩ := e
    cases ek <;> simp only [Prologue.ProKind] at hk <;> simp [isTcColl] at hp
  have hσ0 : V5.Frame.stateAt (code L) X g j = some (some d) := hσ
  rw [hσ0] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  have hne : e.kind ≠ .exit := by
    intro h; obtain ⟨epc, ek⟩ := e; simp only at h; subst h; simp [isTcColl] at hp
  obtain ⟨-, hk⟩ := hev hne
  rw [corr_succ he hσ]
  obtain ⟨epc, ek⟩ := e
  obtain ⟨site, i, tt, aw, a, o'⟩ := dc
  cases site
  case rld st jj =>
    obtain ⟨vals, hk⟩ := hk
    simp only at hk
    subst hk
    exact .inl ⟨_, by simp [Correction.next]; rfl, by
      simp only [stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
  case fld st jj =>
    obtain ⟨vals, hk⟩ := hk
    simp only at hk
    subst hk
    exact .inl ⟨_, by simp [Correction.next]; rfl, by
      simp only [stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
  case rldW st jj =>
    simp only [Correction.next]
    split_ifs
    · exact .inl ⟨_, rfl, by
      simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
    · exact .inr rfl
  case fldW st jj =>
    simp only [Correction.next]
    split_ifs
    · exact .inl ⟨_, rfl, by
      simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
    · exact .inr rfl
  case rst st jj =>
    simp only [Correction.next]
    split_ifs with hj
    · exact .inl ⟨_, rfl, by
      simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
    · exact .inl ⟨_, rfl, by
      simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime]; omega⟩
  case rwait st =>
    fin_cases st <;>
      exact .inl ⟨_, rfl, by
        simp only [Function.comp, stateTime, Progress.Time.correction, Progress.Time.slotTime]
        omega⟩
  all_goals exfalso
  all_goals simp only at hk
  all_goals first
    | (subst hk; simp [isTcColl] at hp)
    | (obtain ⟨_, hk⟩ := hk; subst hk; simp [isTcColl] at hp)
    | (obtain ⟨_, _, hk⟩ := hk; subst hk; simp [isTcColl] at hp)
    | (obtain ⟨_, _, _, hk⟩ := hk; subst hk; simp [isTcColl] at hp)
    | (obtain ⟨_, _, hk, -⟩ := hk; subst hk; simp [isTcColl] at hp)

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsPollsOn =====
/-! # A waiting thread's next event polls its site's barrier

The generic part of every `ProgressPolls` class's `poll` field (`PollsOn`):

* the role's run invariant holds at the state at the end of a thread's trace (`roleJ_end`): the
  last event of a run that ends in a state does not end the thread (`Run.no_end`), so it fires
  from its state and continues (`Cross.event_cont`), and the invariant's step applies;
* a thread whose machine state at its trace's end is at a poll site reaches, from every run, a
  concrete state of that machine state by local steps (`V5.Frame.end_at`), whose template is that of
  an `mbarrier.try_wait` (`Cross.site_kindOp`): undefined behaviour or a wait with a parity
  below 2, acquiring (`kernel_wait_flags`). When the site's template is never undefined
  behaviour and every wait it fires is on `m` with the parity of the thread's successful polls
  of `m` plus `δ`, the thread's next event polls `m` with that parity (`pollsOn_of_site`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The roles' run invariant at the state at the end of a thread's trace.** -/
theorem roleJ_end (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g : Nat} {d : ThreadD} {t : TState} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hr : Run kernel asms L g {} (X.tr g) (some t)) : roleJ L g d (X.tr g) := by
  rcases hn : (X.tr g).length with _ | n
  · rw [hn, V5.Frame.stateAt_zero] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    rw [List.length_eq_zero_iff.mp hn]
    exact (roleJ_run hpre hg).init
  · rw [hn] at hσ
    have hlt : n < (X.tr g).length := by omega
    have he : X.get (g, n) = some (X.tr g)[n] := List.getElem?_eq_getElem hlt
    have hend := Run.no_end hr _ (List.getElem_mem hlt)
    obtain ⟨d0, t0, ins, u, hσ0, hJ, hat, hi, hc, hf⟩ :=
      Cross.event_cont hpre hX ht (fun g hg => roleJ_run hpre hg) he hend
    have hnext : (code L g).next d0 (X.tr g)[n] = some (some d) := by
      have he' : (X.tr g)[n]? = some (X.tr g)[n] := he
      rw [V5.Frame.stateAt_succ he', hσ0] at hσ
      exact hσ
    have h := (roleJ_run hpre hg).step hJ hat hi hc hf hnext
    have heq : (X.tr g).take n ++ [(X.tr g)[n]] = X.tr g := by
      rw [← Option.toList_some, ← List.getElem?_eq_getElem hlt, ← List.take_add_one,
        List.take_of_length_le (by omega)]
    rwa [heq] at h

/-- **A thread at a poll site polls its barrier next.** When every template of the site at a
concrete state of the thread's machine state is not undefined behaviour, and every wait it fires
is on `m` with the parity of the thread's successful polls of `m` plus `δ`, the thread's next
event polls `m` with that parity. -/
theorem pollsOn_of_site (hpre : Pre P L mem0) {g : Nat} {d : ThreadD} {m : Loc} {δ : Nat}
    (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .wait)
    (hub : ∀ t ins, (code L g).AtD d t → (code L g).inv d →
      kernel.code[(code L g).pc d]? = some ins → ∀ f, eventTmpl asms L g t ins.op ≠ .ub f)
    (hev : ∀ t ins, (code L g).AtD d t → (code L g).inv d →
      kernel.code[(code L g).pc d]? = some ins → ∀ l p ok acq sc u,
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) ⟨(code L g).pc d, .wait l p ok acq sc⟩
        (some u) → l = m ∧ p % 2 = (okPolls m (X.tr g) + δ) % 2) :
    PollsOn L X g m δ := by
  refine ⟨(code L g).pc d, (okPolls m (X.tr g) + δ) % 2, Nat.mod_mod _ _, fun t hr ok => ?_⟩
  obtain ⟨t1, ins, hl, hat, hinv, hc, hout⟩ :=
    V5.Frame.end_at (C := code L) (fun _ hg => sound hpre hg) hg hr hσ (.inl rfl)
  have hop := Cross.site_kindOp d hc
  rw [hk] at hop
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [Cross.kindOp, Bool.false_eq_true] at hop
  rename_i p' b off par acq0 sc0
  have hflags := List.all_eq_true.mp kernel_wait_flags _ (List.mem_of_getElem? hc)
  simp only [Bool.and_eq_true, beq_iff_eq] at hflags
  obtain ⟨rfl, -⟩ := hflags
  rcases eventTmpl_mbarWait_cases (A := asms) (L := L) (g := g) (t := t1) (p := p') (b := b)
    (off := off) (par := par) (acq := true) (sc := sc0) with ⟨f, hf⟩ | ⟨l, q, k, sc', hq2, htm⟩
  · exact absurd hf (hub t1 ⟨gd, _⟩ hat hinv hc f)
  have hfire : ∀ ok', Fires ((code L g).pc d)
      (eventTmpl asms L g t1 (.mbarWait p' b off par true sc0))
      ⟨(code L g).pc d, .wait l q ok' true sc'⟩ (some (k ok')) := fun ok' => by
    rw [htm]
    exact ⟨ok', rfl, rfl⟩
  obtain ⟨rfl, hpar⟩ := hev t1 ⟨gd, _⟩ hat hinv hc l q true true sc' _ (hfire true)
  have hq : q = (okPolls l (X.tr g) + δ) % 2 := by omega
  subst hq
  have hpc : t1.pc = (code L g).pc d := atD_pc hat
  refine ⟨t1, k ok, sc', hl, eventTmpl asms L g t1 (.mbarWait p' b off par true sc0), hout, ?_⟩
  rw [hpc]
  exact hfire ok

/-- **`pollsOn_of_site` with the roles' run invariant at the trace's end** (which holds when the
thread's run ends in a state; otherwise the poll is vacuous). -/
theorem pollsOn_of_end (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g : Nat} {d : ThreadD} {m : Loc} {δ : Nat}
    (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .wait)
    (hub : roleJ L g d (X.tr g) → ∀ t ins, (code L g).AtD d t → (code L g).inv d →
      kernel.code[(code L g).pc d]? = some ins → ∀ f, eventTmpl asms L g t ins.op ≠ .ub f)
    (hev : roleJ L g d (X.tr g) → ∀ t ins, (code L g).AtD d t → (code L g).inv d →
      kernel.code[(code L g).pc d]? = some ins → ∀ l p ok acq sc u,
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) ⟨(code L g).pc d, .wait l p ok acq sc⟩
        (some u) → l = m ∧ p % 2 = (okPolls m (X.tr g) + δ) % 2) :
    PollsOn L X g m δ := by
  by_cases hrun : ∃ t, Run kernel asms L g {} (X.tr g) (some t)
  · obtain ⟨t, hr⟩ := hrun
    have hJ := roleJ_end hpre hX ht hg hσ hr
    exact pollsOn_of_site hpre hg hσ hk (hub hJ) (hev hJ)
  · exact ⟨0, (okPolls m (X.tr g) + δ) % 2, Nat.mod_mod _ _,
      fun t hr => absurd ⟨t, hr⟩ hrun⟩

/-! ### The state at the trace's end without a run -/

theorem Idle.site_ret (s : Idle.Site) (h : s.pc ∈ [Ref.Sites.exit_0]) : s = .exit := by
  cases s <;> first | rfl | (exfalso; revert h; decide)

theorem Prologue.site_not_ret (s : Prologue.Site) : s.pc ∉ [Ref.Sites.exit_0] := by
  cases s <;> site_decide

/-- A state at the exit's position does not continue. -/
theorem next_ret {g : Nat} {d : ThreadD} {e : Event} (h : (code L g).pc d ∈ [Ref.Sites.exit_0]) :
    (code L g).next d e = none := by
  rcases d with p | r
  · exact absurd h (Prologue.site_not_ret p.site)
  · cases r with
    | idle s =>
      have hs := Idle.site_ret s.site h
      obtain ⟨site⟩ := s
      simp only at hs
      subst hs
      rfl
    | loader d =>
      have hs := Loader.site_ret d.site h
      obtain ⟨site, _⟩ := d
      simp only at hs
      subst hs
      rfl
    | mma d =>
      have hs := Facts.mma_site_ret d.site h
      obtain ⟨site, _⟩ := d
      simp only at hs
      subst hs
      rfl
    | store d =>
      have hs := Facts.store_site_ret d.site h
      obtain ⟨site, _⟩ := d
      simp only at hs
      subst hs
      rfl
    | softmax d =>
      have hs := Facts.soft_site_ret d.site h
      obtain ⟨site, _⟩ := d
      simp only at hs
      subst hs
      rfl
    | corr d =>
      have hs := Facts.corr_site_ret d.site h
      obtain ⟨site, _⟩ := d
      simp only at hs
      subst hs
      rfl

/-- **The roles' run invariant and the machine state's invariant at the trace's end**, when no
site template is undefined behaviour: the last event, if any, does not end the thread (an
undefined behaviour stops the machine, `TcFacts_ub_stop`; an exit leaves it, `next_ret`), so it
fires from its state and continues into the end state. -/
theorem end_good (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) {g : Nat} {d : ThreadD}
    (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) :
    roleJ L g d (X.tr g) ∧ (code L g).inv d := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  rcases hn : (X.tr g).length with _ | n
  · rw [hn, V5.Frame.stateAt_zero] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    rw [List.length_eq_zero_iff.mp hn]
    exact ⟨(roleJ_run hpre hg).init, ⟨by simp, by simp⟩⟩
  rw [hn] at hσ
  have hlt : n < (X.tr g).length := by omega
  have he : X.get (g, n) = some (X.tr g)[n] := List.getElem?_eq_getElem hlt
  have he' : (X.tr g)[n]? = some (X.tr g)[n] := he
  have hend : ¬ EventEnds (X.tr g)[n] := by
    rintro (⟨f, hf⟩ | hx)
    · have hu : X.get (g, n) = some ⟨((X.tr g)[n]).pc, .ub f⟩ := by rw [he, ← hf]
      rcases TcFacts_ub_stop hpre hX ht hok hg hu with h | h
      · have h' : V5.Frame.stateAt (code L) X g n = none := h
        rw [V5.Frame.stateAt_succ he', h'] at hσ
        cases hσ
      · have h' : V5.Frame.stateAt (code L) X g n = some none := h
        rw [V5.Frame.stateAt_succ he', h'] at hσ
        cases hσ
    · have hx' : X.get (g, n) = some ⟨((X.tr g)[n]).pc, .exit⟩ := by rw [he, ← hx]
      obtain ⟨d0, hσ0⟩ := V5.Frame.event_state hC hX ht hx' (fun _ _ h => by cases h)
      obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site hC hX hx' hσ0 (.inl rfl)
      have hret : retOp ins.op = true := retOp_of_fires hf rfl
      have hnx := next_ret (e := (X.tr g)[n]) (OpPcsFast.mem kernel_ret_pcs hc hret)
      rw [V5.Frame.stateAt_succ he', hσ0] at hσ
      change (code L g).next d0 _ = _ at hσ
      rw [hnx] at hσ
      cases hσ
  obtain ⟨d0, t0, ins, u, hσ0, hJ, hat, hi, hc, hf⟩ :=
    Cross.event_cont hpre hX ht (fun g hg => roleJ_run hpre hg) he hend
  have hnext : (code L g).next d0 (X.tr g)[n] = some (some d) := by
    rw [V5.Frame.stateAt_succ he', hσ0] at hσ
    exact hσ
  have h := (roleJ_run hpre hg).step hJ hat hi hc hf hnext
  have heq : (X.tr g).take n ++ [(X.tr g)[n]] = X.tr g := by
    rw [← Option.toList_some, ← List.getElem?_eq_getElem hlt, ← List.take_add_one,
      List.take_of_length_le (by omega)]
  rw [heq] at h
  refine ⟨h, ?_⟩
  rcases ((hC g hg).steps d0).step ins hat hi hc hf with (hs | ⟨d', t', hs, -, hgood⟩) | ⟨hs, -⟩
  · rw [hnext] at hs; cases hs
  · rw [hnext] at hs
    obtain rfl := Option.some.inj (Option.some.inj hs)
    exact hgood.2
  · rw [hnext] at hs; cases hs

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrRstSite =====
/-! # The rescale stores of the correction warps

The store of rescale chunk `j` of stage `st` (`Site.rst st j`) is a `tcgen05.st` from the chunk's
address of sixteen registers; register `p` holds half `p % 2` of the product of pair `p / 2` of
the chunk with `α` (`rs d (p / 2) (p % 2)`), so value `p` of the store is that product
(`rst_store`, from the decoded instruction and the site's register facts). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The register holding value `p` of rescale chunk `j` of stage `st`. -/
@[expose]
def rstReg (st j p : Nat) : Nat := (if st = 0 then 2765 else 3023) + 32 * j - 2 * (p / 2) + p % 2

/-- The sources of the store of rescale chunk `j` of stage `st`. -/
@[expose] def rstSrcs (st j : Nat) : List Opnd := (List.range 16).map fun p => .reg (rstReg st j p)

/-- The instruction at `pc` is a `tcgen05.st` of `ss`. -/
@[expose] def tcStIs (pc : Nat) (ss : List Opnd) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcSt _ ss'⟩ => ss' == ss
  | _ => false

theorem tcStIs_spec {pc : Nat} {ss : List Opnd} (h : tcStIs pc ss = true) :
    ∃ ta, kernel.code[pc]? = some ⟨none, .tcSt ta ss⟩ := by
  unfold tcStIs at h
  split at h
  · rename_i ta' ss' hc
    simp only [beq_iff_eq] at h
    exact ⟨ta', by rw [hc, h]⟩
  · cases h

theorem code_rst_spec (st : Fin 2) (j : Fin 8) :
    ∃ ta, kernel.code[(Site.rst st j).pc]? = some ⟨none, .tcSt ta (rstSrcs st.val j.val)⟩ := by
  apply tcStIs_spec
  revert st j
  decide +kernel

/-- The register of value `p` of a rescale store is the role's `rRs`. -/
theorem rstReg_eq (st : Fin 2) (j : Fin 8) (p : Fin 16) :
    rstReg st.val j.val p.val = rRs st j ⟨p.val / 2, by omega⟩ ⟨p.val % 2, by omega⟩ := by
  revert st j p
  decide +kernel

/-- **A rescale store**: value `p` of the store of chunk `j` is the product
`rs d (p / 2) (p % 2)`. -/
theorem rst_store {L : Launch} {g : Nat} {d : D} {t : TState} {e : Event} {ins : Instr}
    {o : Option TState} {st : Fin 2} {j : Fin 8} (hs : d.site = .rst st j)
    (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) {a : Nat} {vals : List Value}
    (hk : e.kind = .tc (.st a vals .s32x32b)) {p : Nat} (hp : p < 16) :
    vals[p]? = some (rs d (p / 2) (p % 2)) := by
  rw [hs] at hc hf
  obtain ⟨ta, hcs⟩ := code_rst_spec st j
  obtain rfl := Option.some.inj (hc.symm.trans hcs)
  have hv : t.regs (rstReg st.val j.val p) = some (rs d (p / 2) (p % 2)) := by
    rw [rstReg_eq st j ⟨p, hp⟩]
    exact atD_rst hat hs ⟨p / 2, by omega⟩ ⟨p % 2, by omega⟩
  refine fires_tcSt_vals ?_ hf hk (by simp [rstSrcs, hp]) hv
  intro s hs'
  cases hs'

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
