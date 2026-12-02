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
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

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
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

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
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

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
