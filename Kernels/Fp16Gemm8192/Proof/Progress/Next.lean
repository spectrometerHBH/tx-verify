-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Hw.Step.Issue
public import Lemmas.Hw.Step.WarpElect
public import Lemmas.Hw.Step.WarpBar
public import Lemmas.Hw.Step.ExitLast
public import Lemmas.Hw.Step.WarpShfl
public import Lemmas.Hw.Step.SetMaxNReg
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Exec.Order.WarpBarOrdinal
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Hw.Step.Clc
public import Lemmas.Hw.Step.Object
public import Lemmas.Hw.Tcgen05.TcLoadSource
public import Lemmas.Hw.Step.TcLoad
import Kernels.Fp16Gemm8192.Proof.Progress.Tmem
import Kernels.Fp16Gemm8192.Proof.SafeFacts
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Lemmas.Hw.Step.ReadSource
import Kernels.Fp16Gemm8192.Proof.Support

public section

section
/-! # The next event of a released pending thread

A pending thread of a safe execution has a run that ends in a state (`V5.Frame.run_some`), and
its machine is at a state of the kind of its site: by local steps it reaches a concrete state
whose template is undefined behaviour or of that kind (`ThreadFacts.fire`, `next_fire`). A
template of undefined behaviour is performed (`V5.Descent.ub_steps`). The classes of the other kinds
take the template apart (`NextPlain.lean`, …). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread at a state of a kind other than a warp collective has made an event: its machine
starts at the prologue's shuffle. -/
theorem ne_nil_of_kind {g : Nat} {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d ≠ .warp) :
    X.tr g ≠ [] := by
  intro h0
  have h0' : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.shfl, 0⟩)) := by
    rw [h0]
    rfl
  rw [h0'] at hσ
  cases hσ
  exact hk rfl

/-- **The next event of a pending thread of a safe execution**: its run ends in a state, from
which local steps reach a concrete state of its machine state whose template is undefined
behaviour or of its site's kind. -/
theorem next_fire (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) (hub : ¬ HasUb X)
    {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) :
    ∃ t t1 m, Run kernel Prod L g {} (X.tr g) (some t) ∧
      Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ (code L g).AtD d t1 ∧
      out kernel Prod L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl L g (nextKind d) m) := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  obtain ⟨t1, m, hl, hat, hout, hm⟩ := ht.fire hp.1 hσ hrun
  exact ⟨t, t1, m, hrun, hl, hat, hout, hm⟩

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The lanes of a warp at a collective site

For a pending thread `g` at a collective site (`ThreadD.coll`), whose last event is released:

* no lane of its warp has made an event of an instance of the site (`coll_matched`): the instance
  would hold `g`'s event too (DEP-WARP-SHUFFLE, DEP-WARP-ELECT, DEP-WARP-BARRIER), and `g` has made
  none;
* a lane that stopped before the site or is at an earlier site is pending and ranks below `g`
  (`lane_lower`);
* a lane at the site is released (`lane_released`): it has made no event before the site, or the
  shuffle, or its register request, granted to the whole warp with `g`'s, or warp 0's allocation,
  covered for the whole pair with `g`'s and made by every lane as one warp-collective instance. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every lane of a warp is a member of the full mask. -/
theorem member_full {lane : Nat} (hl : lane < 32) : electMember fullMask lane := by
  refine ⟨hl, ?_⟩
  have h32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
  rw [fullMask, h32, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hl

theorem laneOf_lt (L : Launch) (g : Nat) : laneOf L g < 32 := Nat.mod_lt _ (by norm_num)

/-- **No lane has made an event of an instance of the site.** The instance would hold an event of
`g`, which has made none. -/
theorem coll_matched (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) {g h : Nat}
    (hg : g < L.threads) {d : ThreadD} {s : CollSite}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hs : d.coll = some s)
    (hw : SameWarp L g h) {j : Nat} {e : Event} (he : X.get (h, j) = some e) (hm : s.Matches e)
    (hrun : ∃ t, Run kernel Prod L g {} (X.tr g) (some t)) :
    False := by
  have hwhg : SameWarp L h g := sameWarp_symm hw
  cases s
  case shfl =>
    obtain ⟨pc, m, a, b, c, recv, ok, rfl⟩ := hm
    have hk : X.ShflK (h, j) (((X.tr h).take j).countP Execution.isShfl) :=
      ⟨⟨pc, m, a, b, c, recv, ok, he⟩, rfl⟩
    rcases Step.shfl_lane_of_ready hX he hk hwhg with
      ⟨j', ⟨pc', m', a', b', c', r', o', hg'⟩, -⟩ | ⟨k, pce, hex, -⟩
    · exact ht.coll_none hg hσ hs hg' ⟨pc', m', a', b', c', r', o', rfl⟩
    · exact hrun.elim fun _ hr => hr.no_exit hex
  case warpBar =>
    obtain ⟨pc, inst, rfl⟩ := hm
    obtain ⟨x, m, inst', hy, ⟨pc', hg'⟩⟩ :=
      WarpBar.partner hX hwhg ⟨pc, he⟩ (member_full (laneOf_lt L g))
    obtain ⟨pcy, hy⟩ := hy
    rw [he] at hy
    simp only [Option.some.injEq, Event.mk.injEq, Kind.warpBar.injEq] at hy
    obtain ⟨-, rfl, rfl⟩ := hy
    exact ht.coll_none hg hσ hs hg' ⟨pc', inst, rfl⟩
  all_goals
    obtain ⟨inst, leader, rfl⟩ := hm
    obtain ⟨x, pc1, pc', mask1, mask', inst1, l1, l', hy, hg'⟩ :=
      ElectOrd.partner hX hwhg he (member_full (laneOf_lt L g))
    have hy' : X.get (h, j) = some ⟨pc1, .elect mask1 inst1 l1⟩ := hy
    rw [he] at hy'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at hy'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hy'
    obtain ⟨rfl, rfl, -, -⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ he hg' hwhg
    exact ht.coll_none hg hσ hs hg' ⟨inst, l', rfl⟩

/-- A thread at a collective site other than the shuffle has made an event. -/
theorem coll_ne_nil (ht : ThreadFacts L X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    {d : ThreadD} {s : CollSite} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some
      (some d))
    (hs : d.coll = some s) (hsh : s ≠ .shfl) : X.tr g ≠ [] := by
  have hb := ht.coll_before hg (noUb_of hub g) hσ hs
  cases s
  case shfl => exact absurd rfl hsh
  case elect => obtain ⟨e, he, -⟩ := hb; rw [he]; simp
  case warpBar =>
    obtain ⟨j, pc, grp, dst, act, hj, -⟩ := hb
    intro h0
    have := len_of_get hj
    simp [h0] at this
  all_goals exact List.ne_nil_of_length_pos hb.1

/-- **A lane that stopped before the site, or is at an earlier site, is pending and ranks below
`g`.** -/
theorem lane_lower (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) (hub : ¬ HasUb X)
    {g h : Nat} (hg : g < L.threads) {d : ThreadD} {s : CollSite}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hs : d.coll = some s)
    (hrel : Step.Released L X g) (hw : SameWarp L g h)
    (hlow : (V5.Frame.stateAt (code L) X h (X.tr h).length = none ∧
      (∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩) ∧
        s ≠ .shfl) ∨
      ∃ d', V5.Frame.stateAt (code L) X h (X.tr h).length = some (some d') ∧ d'.exitOff = none ∧
        d'.vtime L h (X.tr h) + 2 ≤ d.vtime L g (X.tr g)) :
    Descent.Obl L X (.thread h) ∧ rank L X (.thread h) < rank L X (.thread g) := by
  have hrg : rank L X (.thread g) = d.vtime L g (X.tr g) := by
    rw [rank_released hrel, threadTime_of hσ (ThreadD.coll_exitOff hs)]
  have hrh := rank_thread_le (L := L) (X := X) (g := h)
  have hsh : s ≠ .shfl := by
    rcases hlow with ⟨-, -, h⟩ | ⟨d', -, -, hv⟩
    · exact h
    · rintro rfl
      have := ThreadD.coll_vtime hs L g (X.tr g)
      cases d with
      | inl p =>
        obtain ⟨site, w⟩ := p
        cases site <;> simp [ThreadD.coll] at hs
        simp [ThreadD.vtime, Prologue.Site.vtime] at hv
      | inr r =>
        cases r with
        | mma m => obtain ⟨site, _, _, _, _, _, _, _⟩ := m; cases site <;> simp [ThreadD.coll] at hs
        | sched sd => obtain ⟨site, _, _, _, _⟩ := sd; cases site <;> simp [ThreadD.coll] at hs
        | loader l => simp [ThreadD.coll] at hs
        | cons c => simp [ThreadD.coll] at hs
  have hne := coll_ne_nil ht hub hg hσ hs hsh
  have hcl : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by rw [hw.1.2.2]
  have hv2 := ThreadD.coll_vtime hs L g (X.tr g) hsh
  rcases hlow with ⟨hn, hnx, -⟩ | ⟨d', hσh, hx, hv⟩
  · refine ⟨⟨hw.1.2.1, not_canceled_of_peer hX hg hne hcl, hnx⟩, ?_⟩
    have h0 : threadTime L X h = 0 := by simp [threadTime, hn]
    omega
  · have hnx : ∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩ := by
      intro pc hl
      rw [ht.exited_state hw.1.2.1 hl] at hσh
      cases hσh
    refine ⟨⟨hw.1.2.1, not_canceled_of_peer hX hg hne hcl, hnx⟩, ?_⟩
    rw [threadTime_of hσh hx] at hrh
    omega

/-- A thread without events is released. -/
theorem released_nil {Y : Execution} {h : Nat} (h0 : Y.tr h = []) : Step.Released L Y h :=
  Step.Released.of_get fun q hq => by simp [Execution.get, h0] at hq

/-- A thread whose last event is no cluster operation, register request, Tensor Core operation,
named barrier or group wait is released: its last event does not block. -/
theorem released_of_kind {h : Nat} {q : Event}
    (hq : X.get (h, (X.tr h).length - 1) = some q) (hcl : ∀ op, q.kind ≠ .cluster op)
    (hsr : ∀ inc n inst, q.kind ≠ .setMaxReg inc n inst) (htc : ∀ k, q.kind ≠ .tc k)
    (hb : ∀ id c m, q.kind ≠ .bar id c m) (hbw : ∀ m n, q.kind ≠ .bulkWait m n)
    (haw : ∀ n, q.kind ≠ .asyncWait n) : Step.Released L X h := by
  refine Step.Released.of_get fun q' hq' hk => ?_
  rw [hq] at hq'
  obtain rfl := Option.some.inj hq'
  obtain ⟨pc, k⟩ := q
  cases k <;> simp_all [Kind.resume]

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a plain event or the exit

A released pending thread whose next event is plain performs it: a fence, a CLC response query
and a bulk commit use no mbarrier object and no Tensor Core (`V5.Descent.quiet_steps`, in the safe
execution); a store without release semantics, the allocation's store of its address
(at the column of the recorded allocation, 0) and the exit are outside the asynchronous
instructions (`Step.plain_counted_extension`).
Undefined behaviour in their place is performed as well (`V5.Descent.ub_steps`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel's exempt conflicting pairs are ordered: every conflicting pair is. -/
theorem strongOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    StrongOrdered L X :=
  (Memory.conflicts_ordered hpre hX).strongOrdered

/-- A template that is an allocation's address store comes from the allocation instruction. -/
theorem allocOp_of_store {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {dst : Loc} {u : TState} (h : eventTmpl A L g t op = .tcAllocStore dst u) :
    allocOp op = true := by
  have hf : Fires 0 (eventTmpl A L g t op)
      ⟨0, .wr { loc := dst, size := 4 } (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩ (some u) := by
    rw [h]
    exact ⟨0, by decide, rfl, rfl⟩
  have hop := fires_write_op hf rfl
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
  case mem a =>
    have hm := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := a)
    simp only [eventTmpl] at h
    rw [h] at hm
    exact hm.elim
  case matrix i =>
    exfalso
    simp only [eventTmpl, matrixTmpl, matrixMoveTmpl] at h
    repeat' (first | split at h | cases h)
  all_goals rfl

/-- A pending allocation's address store is at the allocation instruction. -/
theorem out_tcAllocStore {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {dst : Loc}
    {u : TState} (h : out kernel A L g t = .ev (.tcAllocStore dst u)) :
    ∃ ins, kernel.code[t.pc]? = some ins ∧ allocOp ins.op = true := by
  unfold out at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i ins hc
      refine ⟨ins, hc, ?_⟩
      split at h
      · cases h
      · cases h
      · split at h
        · split at h <;> cases h
        · exact allocOp_of_store (Out.ev.inj h)

/-- No atomic of the kernel releases: it issues none. -/
theorem rmw_no_release (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) :
    ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false :=
  fun _ _ _ _ _ h => (Safety.no_rmw hX ht h).elim

/-- The kernel issues no thread fence. -/
theorem no_fence (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) :
    ∀ e sem s, ¬ X.ThreadFence e sem s :=
  fun _ _ _ h => Safety.no_threadFence hX ht h

/-- **A released pending thread at a plain event steps.** -/
theorem plain_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .plain)
    (hrel : Step.Released L X g) {obligation : Descent.Obligation} :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X obligation := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  have hub : ¬ HasUb X := fun h => hsafe (.inl h)
  obtain ⟨t, t1, m, hrun, hl, hat, hout, hm⟩ := next_fire ht hX hub hp hσ
  rw [hk] at hm
  -- a thread whose last event is an allocation is at the allocation's address store
  have hprev : ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
      ∃ p : Prologue.D, d = .inl p ∧ p.site = .allocWrite := by
    intro pc grp dst n hget
    obtain ⟨-, -, -, hsh, d', hd', hafter⟩ :=
      ht.tmem_event hg (fun _ _ _ he => hub ⟨_, _, _, he⟩) hget
    have h0 : tmemOps ((X.tr g).take ((X.tr g).length - 1)) = 0 := by
      have := lt_of_tmemShape hsh
      generalize tmemOps ((X.tr g).take ((X.tr g).length - 1)) = k at hsh this
      interval_cases k <;> simp_all [TmemShape]
    have hlen : (X.tr g).length - 1 + 1 = (X.tr g).length := by
      have := len_of_get hget
      simp only at this
      omega
    rw [hlen, hσ] at hd'
    obtain rfl := Option.some.inj (Option.some.inj hd').symm
    rw [h0] at hafter
    obtain ⟨p, rfl, hs | hs⟩ := hafter
    · exact ⟨p, rfl, hs⟩
    · simp [nextKind, prologueKind, hs] at hk
  rcases hm with ⟨f, rfl⟩ | ⟨fk, fo, u, rfl⟩ | ⟨u, rfl⟩ | ⟨q, r, u, rfl⟩ | ⟨a, bs, u, rfl, hr⟩ |
    ⟨dst, u, rfl⟩ | ⟨u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact V5.Descent.quiet_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩ (.inl ⟨_, _, rfl⟩)
  · exact V5.Descent.quiet_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩ (.inr (.inl rfl))
  · exact V5.Descent.quiet_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩
      (.inr (.inr (.inl ⟨q, r, rfl⟩)))
  · -- an ordinary store: the thread is not at an allocation's address store
    have hnot : ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → False := by
      intro pc grp dst n hget
      obtain ⟨p, rfl, hs⟩ := hprev pc grp dst n hget
      exact CodeParams.allocWrite_no_wr hs hat hout
    have hres : Tmem.Pair.ResultOk L (X.snoc g ⟨t1.pc, .wr a bs⟩ (fun _ => none)) :=
      hX.tmemPairResult.snoc_last fun pc grp dst n hget => (hnot pc grp dst n hget).elim
    exact .inl (Step.plain_counted_extension hX hg (.inl hne) hrel hrun hl (o := some u)
      (e := ⟨t1.pc, .wr a bs⟩) ⟨_, hout, rfl, rfl⟩ hr (by simp [Kind.isTma, hr])
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
      hres (prod_wf _))
  · -- the allocation's address store, of the recorded allocation's column 0
    -- the thread is at the prologue's allocation write: the allocation instruction at a plain site
    obtain ⟨ins, hc, ha⟩ := out_tcAllocStore hout
    obtain ⟨p, rfl, hsite⟩ := alloc_site (L := L) (g := g)
      (by rw [← (code L g).atD_pc hat]; exact hc) ha
    have hsite : p.site = .allocWrite := by
      rcases hsite with h | h
      · simp [nextKind, prologueKind, h] at hk
      · exact h
    let e : Event := ⟨t1.pc, .wr { loc := dst, size := 4 }
      (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩
    have hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none)) := by
      apply hX.tmemPairResult.snoc
      intro pc a bs he _ pc' grp dst' n hget key x base hx hwi hwa
      simp only [e, Event.mk.injEq, Kind.wr.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      rw [(Tmem.Pair.alloc_zero hX (ht.warpOps hpre) hx n base hwa).2]
    exact .inl (Step.plain_counted_extension hX hg (.inl hne) hrel hrun hl (o := some u)
      (e := e) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl (by simp [e, Kind.isTma])
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
      hres (prod_wf _))
  · exact V5.Descent.quiet_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩
      (.inr (.inr (.inr rfl)))

/-- **A released pending thread at its exit steps**: it exits. -/
theorem exit_next_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .exit)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX hub hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | rfl
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.plain_counted_extension hX hg (.inl hne) hrel hrun hl (o := none)
      (e := ⟨t1.pc, .exit⟩) ⟨_, hout, rfl, rfl⟩ trivial rfl
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (prod_wf _))

/-- **A released pending thread at a read steps.** -/
theorem read_next_steps (ht : ThreadFacts L X) (hsg : SyncGuarded L kernel X)
    (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .read)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX hub hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨a, k, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.read_source_counted_extension hX hg hne hrel hrun hl hout
      (fun _ _ _ => prod_wf _) hsg)

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a copy issue or a cancellation request

A released pending thread whose next event issues a TMA load or a TMA store issues it
(`Step.issue_counted_extension`): the copy's effects are independent observations, none at
issue. A thread whose next event is a cancellation request issues it after the running clusters'
tasks are launched (`Step.prepare_launched`, an extension of the same size), with the targets the
request selects (`Step.cancelSpec_targets`, `Step.clc_issue_counted_extension`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at a TMA load steps.** -/
theorem tensorLoad_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
      (hk : nextKind d = .tensorLoad)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨a, s, u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.issue_counted_extension hX (noMixed_of_safe hsafe) (noRace_of_safe hsafe)
      (strongOrdered hpre hX)
      hg hne hrel hrun hl (e := ⟨t1.pc, .tensorIssue a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
      (.inl ⟨a, s, rfl⟩) (prod_wf _) (hsg.snoc ht.no_release (rmw_no_release ht hX) (no_fence ht hX)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at a TMA store steps.** -/
theorem tensorStore_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
      (hk : nextKind d = .tensorStore)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨a, s, u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.issue_counted_extension hX (noMixed_of_safe hsafe) (noRace_of_safe hsafe)
      (strongOrdered hpre hX)
      hg hne hrel hrun hl (e := ⟨t1.pc, .tensorStore a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
      (.inr (.inl ⟨a, s, rfl⟩)) (prod_wf _) (hsg.snoc ht.no_release (rmw_no_release ht hX)
        (no_fence ht hX)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)))

/-- Every running cluster's task is a valid task of the launch. -/
theorem cluster_validTask (hpre : Pre P L mem0) {h : Nat} (hh : h < L.threads) :
    Clc.ValidTask L (L.clusterOfCta (h / L.block)) := by
  have hb := hpre.block
  have hh' : h < 1024 * 384 := by simpa [Launch.threads, hb, hpre.grid] using hh
  rw [clc_valid_task_iff hpre.oneDimLaunch hpre.grid hpre.cluster, clusterOfCta_eq hpre, hb]
  omega

/-- **A released pending thread at a cancellation request steps**, after the running clusters'
tasks are launched. -/
theorem clcIssue_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X)
    (hsafe : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ Unsafe L kernel Prod mem0 Y)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d
      = .clcIssue)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ :=
    next_fire ht hX (fun h => hsafe X hX (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨s, ts, u, rfl, hspec⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  obtain ⟨st, hZ, hle, hown⟩ := Step.prepare_launched (A := Prod)
    (fun a ha Y => prod_wf (L := L) (mem0 := mem0) Y a ha) hX
    (fun h hh => cluster_validTask hpre hh)
  have hv : L.oneDimLaunch := hpre.oneDimLaunch
  obtain ⟨Y, hY, hZY, hsize⟩ := Step.clc_issue_counted_extension (X := { X with clcState := st })
    hZ (noMixed_of_safe (hsafe _ hZ)) (noRace_of_safe (hsafe _ hZ))
    (strongOrdered hpre hZ) hg hne
    (hrel.clcState st) hrun hl
    (o := some u) (pc := t1.pc) ⟨_, hout, rfl, rfl⟩
    (Step.cancelSpec_targets hv hg hspec _) hown (prod_wf _)
    (SyncGuarded.snoc (X := { X with clcState := st })
      ⟨hsg.spin, hsg.noMemSync, hsg.noFault⟩ ht.no_release
      (fun e pc a o n h => rmw_no_release ht hX e pc a o n h)
      (fun e sem sc ⟨pc, h⟩ => no_fence ht hX e sem sc ⟨pc, h⟩) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  exact .inl ⟨Y, hY, Execution.le_trans hle hZY, hsize⟩

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at an mbarrier initialization or arrival

A released pending thread whose next event initializes or arrives on an mbarrier performs it,
with the object's checked record of it (`V5.Descent.object_steps`): the record carries the
transition's reply or its fault, so no readiness of the object is needed. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 AsyncCopy MBarrier

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at an mbarrier initialization steps.** -/
theorem init_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .init)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨l, c, u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · refine V5.Descent.object_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩
      (.inr ⟨l, c, rfl⟩) (mb := l) (act := .init c) (fun _ _ h => by cases h) fun l' => ?_
    by_cases h : l' = l
    · subst h
      simp [objectAction, snoc_get_new]
    · simp [objectAction, snoc_get_new, h, Ne.symm h]

/-- **A released pending thread at an mbarrier arrival steps.** -/
theorem arrive_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .arrive)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨l, tx, u, c, rl, sc, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · refine V5.Descent.object_steps prod_wfFree hX hsafe (strongOrdered hpre hX) hsg
      ht.no_release (rmw_no_release ht hX) (no_fence ht hX) hg (.inl hne) hrel hrun hl hout
      ⟨rfl, rfl⟩
      (.inl ⟨l, tx, c, rl, sc, rfl⟩) (mb := l) (act := .arrive c tx) (fun _ _ h => by cases h)
      fun l' => ?_
    by_cases h : l' = l
    · subst h
      simp [objectAction, snoc_get_new]
    · simp [objectAction, snoc_get_new, h, Ne.symm h]

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at an MMA or a Tensor Core commit

A released pending thread whose next event is an MMA or a Tensor Core commit issues it: one lane
issues it alone, so it is appended in the safe execution (`Step.tc_counted_extension`). The MMA's
completion and the commit's deliveries are asynchronous obligations of their own. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at an MMA steps.** -/
theorem mma_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .mma)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨dc, s, acc, ms, u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.tc_counted_extension hX (noMixed_of_safe hsafe) (noRace_of_safe hsafe)
    (strongOrdered hpre hX) hg
      hne hrel hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (prod_wf _)
      (hsg.snoc ht.no_release (rmw_no_release ht hX) (no_fence ht hX)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at a Tensor Core commit steps.** -/
theorem commit_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .commit)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨s, u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · exact .inl (Step.tc_counted_extension hX (noMixed_of_safe hsafe) (noRace_of_safe hsafe)
    (strongOrdered hpre hX) hg
      hne hrel hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (prod_wf _)
      (hsg.snoc ht.no_release (rmw_no_release ht hX) (no_fence ht hX)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h)))

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a Tensor Memory load and its wait

* A released pending thread whose next event is a Tensor Memory load issues it, each register slot
  returning the value the last write of its cell left (`Step.loadVals`): the kernel's MMA layouts
  are injective, so that value is unique, and it is a single-precision float, a whole word
  (`TmemWords`). A load's wait is issued as is (`tc_load_next_steps`).
* A pending thread whose last event is an unreleased load or wait has not stopped: in a safe
  execution every word a load returned is a single-precision float (`load_word_f32`), so
  the wait's conversions succeed and the thread is at a consumer's state (`ThreadFacts.
  cons_data_next`); a lane of its warp lags behind (`tc_wait_steps`, `tc_data_steps`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every word a Tensor Memory load returns is a single-precision float**, in a safe execution:
the word has a source write (`TcSupported`) and contains its value (`LoadReadOk`). -/
theorem load_word_f32 (hX : Consistent L kernel Prod mem0 X) (hw : TmemWords L X)
    (hsafe : ¬ Unsafe L kernel Prod mem0 X) {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    {v : Value} (hl : X.TLd e a vals sh) (hv : v ∈ vals) : ∃ r, v = .float .f32 r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨cell, hcell⟩ : ∃ cell, TcMma.LoadCell L X e j cell :=
    ⟨_, a, vals, sh, hl, hj, rfl⟩
  obtain ⟨source, value, hrs, hwr⟩ := sourceSafe_of_safe hsafe .ld e cell ⟨j, hcell⟩
  obtain ⟨word, hword, hc⟩ := hX.tcRead.1 e a vals sh j source cell value hl hcell hrs hwr
  obtain ⟨r, rfl⟩ := hw.2 _ _ _ hwr
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hword
  rw [hword]
  rcases hc with ⟨-, rfl⟩ | ⟨hb, -⟩
  · exact ⟨r, rfl⟩
  · simp [Value.bytes, FloatFmt.bytes] at hb

/-- **A released pending thread at a Tensor Memory load or a load's wait steps.** -/
theorem tc_load_next_steps (ht : ThreadFacts L X) (hw : TmemWords L X)
    (hsg : SyncGuarded L kernel X) (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d = .tcLoad)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire ht hX (fun h => hsafe (.inl h)) hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨a, n, sh, k, rfl⟩ | ⟨u, rfl⟩
  · exact V5.Descent.ub_steps prod_wfFree hX hg hne hrel hrun hl hout
  · refine .inl (Step.tc_load_counted_extension hX hg hne hrel hrun hl
      (o := some (k (Step.loadVals L Prod X g sh a n)))
      ⟨_, hout, _, Step.loadVals_length, rfl, rfl⟩ ?_ (prod_wf _))
    intro j v hj hv
    rw [Step.loadVals_length] at hj
    refine ⟨Step.loadVals_spec hX hsg hw.1 hj hv, ?_⟩
    obtain ⟨s, hs, -⟩ := hv
    obtain ⟨r, rfl⟩ := hw.2 _ _ _ hs
    rfl
  · exact .inl (Step.tccoll_counted_extension hX hg (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun) (hX.tcRead_snoc_tc nofun)
      (prod_wf _))

/-- **Progress at an unreleased Tensor Memory data event.** Its thread is at a consumer's state:
the words its loads returned are single-precision floats. A lane of its warp lags behind. -/
theorem tc_data_steps (ht : ThreadFacts L X) (hw : TmemWords L X)
    (hsafe : ¬ Unsafe L kernel Prod mem0 X)
    (hmax : Maximal L kernel Prod mem0 X) (hagree : AllResponsesAgree L X)
    (hexit : ClusterExitAll L X) {g : Nat} (hp : V5.Frame.Pending L X g) {e : Event}
    (hlast : X.get (g, (X.tr g).length - 1) = some e) (hd : isTcData e = true)
    (hnr : ¬ Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub : ¬ HasUb X := fun h => hsafe (.inl h)
  have hlen := len_of_get hlast
  simp only at hlen
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hlast
  obtain ⟨c, hσ⟩ := ht.cons_data_next hg hlast hd hd0
    (fun _ pc a vals sh _ hk v hv => load_word_f32 hX hw hsafe ⟨pc, hk⟩ hv)
  rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega] at hσ
  exact tc_wait_steps ht hub hmax hagree hexit hp hσ hlast hd hnr

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end
