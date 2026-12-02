-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Lemmas.Hw.Tmem.PairProtocol
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
import Lemmas.V5.Core.Values
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape

section

public section

/-! # The startup's memory accesses

`startup_mem`: the startup's (below pc 103) only memory accesses are warp 0's: the allocation's
store of the allocated column (`< 2 ^ 16`) to the four bytes of the shared word
`Region.tmemWord` (pc 91), and the read-back at pc 92. It makes no other access (`nc`, `rmw`).
`memRow_startup` is the row `MemRow.Startup`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The startup's memory accesses**: a write is the allocation word's store in warp 0, a read
is the read-back of the same word at pc 92 in warp 0, and there is no other access. -/
theorem startup_mem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hpc : e.pc < 103) :
    (∀ a v, e.kind = .wr a v → warpOf L g = 0 ∧ e.pc = 91 ∧
      a = { loc := wsLoc L (g / L.block) Region.tmemWord.lo, size := 4 } ∧
      ∃ col, col < 2 ^ 16 ∧ v = (b32 col).toBytes) ∧
    (∀ a bs, e.kind = .rd a bs → warpOf L g = 0 ∧ e.pc = 92 ∧
      MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 a) ∧
    (∀ a bs, e.kind ≠ .nc a bs) ∧ (∀ a op v, e.kind ≠ .rmw a op v) := by
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    simp [hf]
  obtain ⟨⟨site, x1, x2⟩, _, -, hW, hev, hx, hpc'⟩ :=
    RoleView.startup_at hp hX hFw he (fun f h => hu ⟨f, h⟩) hpc
  cases site with
  | allocSt =>
    obtain ⟨-, -, -, hw⟩ := hW
    obtain ⟨col, hcol, hk⟩ := hev
    simp only [hk, Kind.wr.injEq, reduceCtorEq, false_implies, implies_true, ne_eq,
      not_false_eq_true, and_true]
    rintro a v ⟨rfl, rfl⟩
    exact ⟨hw, hpc', rfl, col, hcol, rfl⟩
  | ld =>
    obtain ⟨-, -, -, hw⟩ := hW
    rcases hev with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [hk, reduceCtorEq, false_implies, implies_true, ne_eq, not_false_eq_true,
        and_true, true_and]
      rintro a' bs' ⟨rfl, rfl⟩
      refine ⟨hw, hpc', ?_, hs⟩
      have hS := sharedBase_lt hp
      rw [hl]
      simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
        Loc.at, wsLoc, Region.lo, Loc.mk.injEq, true_and]
      omega
    · exact absurd ⟨f, hk⟩ hu
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> simp [hk]
  | elect j => obtain ⟨_, _, -, hk⟩ := hev; simp [hk]
  | enter r => simp [Startup.exitOf] at hx
  | init n => have hk : e.kind = _ := hev; simp [hk]
  | fence => have hk : e.kind = _ := hev; simp [hk]
  | alloc => have hk : e.kind = _ := hev; simp [hk]
  | trap => have hk : e.kind = _ := hev; simp [hk]
  | relinq => have hk : e.kind = _ := hev; simp [hk]
  | bar => have hk : e.kind = _ := hev; simp [hk]

/-- **Row `MemRow.Startup`**. -/
theorem memRow_startup (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Startup P L X := by
  intro g k e _ he hat hm
  obtain ⟨hwr, hrd, hnc, hrmw⟩ := startup_mem hp hX hFw he hat
  have hw : ∀ (h : warpOf L g = 0), MbarRow.warp L g = 0 := fun h => by
    simp only [warpOf, tidOf_eq hp] at h
    simp only [MbarRow.warp, tidOf_x_eq hp, h]
  rcases hm with ⟨a, bs, hk⟩ | ⟨a, bs, hk⟩ | ⟨a, bs, hk⟩ | ⟨a, o, n, hk⟩
  · obtain ⟨h0, h92, hws⟩ := hrd a bs hk
    exact ⟨hw h0, .inr ⟨h92, a, bs, hk, hws⟩⟩
  · exact absurd hk (hnc a bs)
  · obtain ⟨h0, -, rfl, -⟩ := hwr a bs hk
    exact ⟨hw h0, .inl ⟨_, bs, hk, rfl, rfl⟩⟩
  · exact absurd hk (hrmw a o n)

/-- **No access of the startup covers an mbarrier's bytes** (the startup part of `bytes`): its
store and its read-back name the allocation word, below the first mbarrier of the lane's CTA. -/
theorem startup_mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hat : MbarRow.StartupAt e.pc) (hm : MemRow.MemEvent e) :
    ∃ a : Acc, ((∃ bs, e.kind = .rd a bs) ∨ ∃ bs, e.kind = .wr a bs) ∧ a.loc.space = .shared ∧
      a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  obtain ⟨-, h⟩ := memRow_startup hp hX hFw hg he hat hm
  have hb : ∀ a : Acc, MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 a →
      a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
    rintro a ⟨hl, hs⟩
    rw [hl, hs]
    exact ⟨rfl, rfl, by simp only [wsLoc]; omega, by simp only [wsLoc, Region.lo]; omega⟩
  rcases h with ⟨a, bs, hk, hw⟩ | ⟨-, a, bs, hk, hw⟩
  · exact ⟨a, .inr ⟨bs, hk⟩, hb a hw⟩
  · exact ⟨a, .inl ⟨bs, hk⟩, hb a hw⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The startup's Tensor Memory events

`startup_tc`: a startup event (below pc 103) on Tensor Memory is warp 0's allocation of all 512
columns of CTA group 1, whose address goes to the shared word `Region.tmemWord`, or its
relinquishment of the allocation permit; `tmemRow_startup` is the row `TmemRow.Startup`.
`startup_tmemShape`: the allocation is the thread's first paired Tensor Memory operation and the
relinquishment its second (the ledger's count `Startup.RefT`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The startup's `tcgen05` events**: the allocation and the relinquishment, in warp 0. -/
theorem startup_tc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hpc : e.pc < 103) {c : TcKind}
    (hk : e.kind = .tc c) :
    warpOf L g = 0 ∧
      (c = .resource .one (some (wsLoc L (g / L.block) Region.tmemWord.lo)) (.alloc 512) ∨
        c = .resource .one none .relinquish) := by
  obtain ⟨⟨site, x1, x2⟩, _, -, hW, hev, hx, -⟩ :=
    RoleView.startup_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hpc
  cases site with
  | alloc =>
    obtain ⟨-, -, -, hw⟩ := hW
    have hk' : e.kind = _ := hev
    rw [hk] at hk'
    cases hk'
    exact ⟨hw, .inl rfl⟩
  | relinq =>
    obtain ⟨-, -, -, hw⟩ := hW
    have hk' : e.kind = _ := hev
    rw [hk] at hk'
    cases hk'
    exact ⟨hw, .inr rfl⟩
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk'⟩ := hev <;> rw [hk] at hk' <;> cases hk'
  | elect j => obtain ⟨_, _, -, hk'⟩ := hev; rw [hk] at hk'; cases hk'
  | allocSt => obtain ⟨col, -, hk'⟩ := hev; rw [hk] at hk'; cases hk'
  | ld => rcases hev with ⟨a, bs, hk', -⟩ | ⟨f, hk'⟩ <;> rw [hk] at hk' <;> cases hk'
  | enter r => simp [Startup.exitOf] at hx
  | init n => have hk' : e.kind = _ := hev; rw [hk] at hk'; cases hk'
  | fence => have hk' : e.kind = _ := hev; rw [hk] at hk'; cases hk'
  | trap => have hk' : e.kind = _ := hev; rw [hk] at hk'; cases hk'
  | bar => have hk' : e.kind = _ := hev; rw [hk] at hk'; cases hk'

/-- **Row `TmemRow.Startup`**. -/
theorem tmemRow_startup (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Startup P L X := by
  intro g k e c _ he hat hk
  obtain ⟨hw, h⟩ := startup_tc hp hX hFw he hat hk
  refine ⟨?_, ?_⟩
  · simp only [warpOf, tidOf_eq hp] at hw
    simp only [MbarRow.warp, tidOf_x_eq hp, hw]
  · rcases h with rfl | rfl
    · exact .inl ⟨_, hk⟩
    · exact .inr hk

/-- **The startup's paired operations are its thread's first and second**: a startup event on
Tensor Memory resources has the shape (`Tmem.Pair.TmemShape`) of the thread's count of paired
operations before it. -/
theorem startup_tmemShape (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : MbarRow.StartupAt e.pc)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    Tmem.Pair.TmemShape (Tmem.Pair.tmemOps ((X.tr g).take k)) act := by
  obtain ⟨⟨site, x1, x2⟩, hT, hE, hx⟩ :=
    startup_tmem hp hX hFw he (fun f h => by rw [hk] at h; cases h) hat
  cases site with
  | sh j => fin_cases j <;> simp [Startup.Ev, hk] at hE
  | enter r => simp [Startup.exitOf] at hx
  | alloc =>
    obtain ⟨h0, -⟩ := hT
    simp only [Startup.Ev, hk, Kind.tc.injEq, TcKind.resource.injEq] at hE
    rw [h0, hE.2.2]
    rfl
  | relinq =>
    obtain ⟨h1, -⟩ := hT
    simp only [Startup.Ev, hk, Kind.tc.injEq, TcKind.resource.injEq] at hE
    rw [h1, hE.2.2]
    rfl
  | _ => simp [Startup.Ev, hk] at hE

/-- **Warp 0 reaches barrier 0 after its allocation and relinquishment**: a startup barrier-0
event of a lane of warp 0 follows two paired operations of its thread. -/
theorem startup_bar0_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : MbarRow.StartupAt e.pc)
    {cnt : Option Nat} {mode : BarMode} (hk : e.kind = .bar 0 cnt mode)
    (hw : MbarRow.warp L g = 0) : Tmem.Pair.tmemOps ((X.tr g).take k) = 2 := by
  have hw' : warpOf L g = 0 := by
    simp only [MbarRow.warp, tidOf_x_eq hp] at hw
    simp only [warpOf, tidOf_eq hp, hw]
  obtain ⟨⟨site, x1, x2⟩, sh, hT, hW, hE, hx⟩ :=
    startup_tmemW hp hX hFw he (fun f h => by rw [hk] at h; cases h) hat
  cases site with
  | sh j => fin_cases j <;> simp [Startup.Ev, hk] at hE
  | enter r => simp [Startup.exitOf] at hx
  | bar =>
    obtain ⟨-, -, hx2⟩ := hW
    simp only [Startup.RefT] at hT
    simp only at hx2
    rw [hT, hx2, Startup.warpW_ne hp, hw']
    rfl
  | _ => simp [Startup.Ev, hk] at hE

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The startup's allocation word

The startup's facts on the shared word `Region.tmemWord` that receives the allocated Tensor
Memory column, over the trace:

* `wr_lane`: a startup store (the allocation's second step) is made by lane 0;
* `wr_unique`: a CTA's startup stores are one event (lane 0 of warp 0 stores once: the startup
  machine's sites rise along a thread, `Startup.measure_step`);
* `rd_alloc`: the read-back at pc 92 follows its thread's allocation request naming the word
  (the startup's count of paired Tensor Memory operations is 1 there, and the only operation
  before it is the allocation, `startup_tmemShape`);
* `alloc_after`, `alloc_store`: the next event of a lane whose last event is the allocation is
  lane 0's store of the word at pc 91, or another lane's read-back at pc 92 (`VProgress.NextEv`).

Every startup state of a thread is reached from startup states only (`pred_inl`), so a state
before a startup state is a startup state of lower measure (`chain`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A startup state of the thread machine came from a startup state by a startup step. -/
private theorem pred_inl {k : Nat} {e : Event} {d : Startup.D} {n : Cls → Nat}
    (he : (X.tr g)[k]? = some e)
    (hσ : threadStateAt P L X g (k + 1) = some (some (.inl d, n))) :
    ∃ d0 n0, threadStateAt P L X g k = some (some (.inl d0, n0)) ∧
      Startup.succ L g d0 e = some (some d) := by
  rw [threadState_succ (P := P) (L := L) he] at hσ
  rcases h : threadStateAt P L X g k with _ | _ | ⟨s, n0⟩ <;> rw [h] at hσ
  · cases hσ
  · cases hσ
  · change (thread P L g).next (s, n0) e = _ at hσ
    rcases s with d0 | ⟨i | r, d'⟩
    · refine ⟨d0, n0, rfl, ?_⟩
      rw [next_startup] at hσ
      rcases hs : Startup.succ L g d0 e with _ | _ | d1 <;> rw [hs] at hσ
      · cases hσ
      · cases hσ
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hσ
        obtain ⟨hσ, -⟩ := hσ
        unfold enterTable V5.SiteMachine.enter at hσ
        split at hσ
        · cases hσ
        · cases hσ
          rfl
    · rw [next_frag] at hσ
      rcases (frag P L g i).next d' e with _ | _ | d1 <;> simp at hσ
    · rw [threadStub_next] at hσ
      cases hσ

/-- **A state before a startup state** is a startup state, lower by the events between. -/
private theorem chain {j : Nat} {d : Startup.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g j = some (some (.inl d, n)))
    (hj : j ≤ (X.tr g).length) {i : Nat} (hi : i ≤ j) :
    ∃ d0 n0, threadStateAt P L X g i = some (some (.inl d0, n0)) ∧
      Startup.measure d0 + (j - i) ≤ Startup.measure d := by
  induction j generalizing d n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨d, n, hσ, by omega⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨d, n, hσ, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[j]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨d0, n0, hσ0, hs⟩ := pred_inl he hσ
    have hm := Startup.measure_step hs
    obtain ⟨d1, n1, hσ1, hle⟩ := ih hσ0 (by omega) (by omega)
    exact ⟨d1, n1, hσ1, by omega⟩

/-- A startup event is fired from a startup state with its site's shape. -/
private theorem ev_inl (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc < 103) :
    ∃ d n, threadStateAt P L X g k = some (some (.inl d, n)) ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, -, hE, hx, -⟩ := startup_state hJ hi hev hpc' hpc
  exact ⟨d, n, hσ, hE, hx⟩

/-- A startup state whose event is a store is the allocation's store. -/
private theorem site_wr {d : Startup.D} {e : Event} {a : Acc} {bs : List Byte}
    (hE : Startup.Ev L g d e) (hx : Startup.exitOf d = none)
    (hk : e.kind = .wr a bs) : d.site = .allocSt := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hE <;> rw [hk] at h <;> cases h
  | elect j => obtain ⟨_, _, -, h⟩ := hE; rw [hk] at h; cases h
  | allocSt => rfl
  | ld => rcases hE with ⟨a, bs, h, -⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | enter r => simp [Startup.exitOf] at hx
  | _ => (have h : e.kind = _ := hE); rw [hk] at h; cases h

/-- The steps into the store and the read-back: the allocation steps to lane 0's store or to
another lane's read-back, the store to the read-back. -/
private theorem succ_into {d0 d : Startup.D} {e : Event}
    (hs : Startup.succ L g d0 e = some (some d)) (hd : d.site = .allocSt ∨ d.site = .ld) :
    (d0.site = .alloc ∧ d.site = if PTX.laneOf L g = 0 then .allocSt else .ld) ∨
      (d0.site = .allocSt ∧ d.site = .ld) := by
  obtain ⟨site, x1, x2⟩ := d0
  cases site with
  | alloc =>
    refine .inl ⟨rfl, ?_⟩
    by_cases hl : PTX.laneOf L g = 0 <;>
      simp only [Startup.succ, hl, ↓reduceIte, Option.some.injEq] at hs <;> subst hs <;> simp [hl]
  | allocSt =>
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    exact .inr ⟨rfl, rfl⟩
  | sh j =>
    simp only [Startup.succ] at hs
    split at hs
    · unfold Startup.word32 at hs
      split at hs
      · fin_cases j
        · obtain rfl := Option.some.inj (Option.some.inj hs); rcases hd with hd | hd <;> cases hd
        · simp only [Option.some.injEq] at hs
          split_ifs at hs <;> subst hs <;> rcases hd with hd | hd <;> cases hd
      · cases hs
    · cases hs
  | elect j =>
    simp only [Startup.succ] at hs
    split at hs
    · fin_cases j
      · obtain rfl := Option.some.inj (Option.some.inj hs); rcases hd with hd | hd <;> cases hd
      · simp only [Option.some.injEq] at hs
        split_ifs at hs <;> subst hs <;> rcases hd with hd | hd <;> cases hd
    · cases hs
  | init n =>
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    simp only [Startup.initSucc] at hd
    rcases hd with hd | hd <;> split at hd <;> cases hd
  | ld =>
    simp only [Startup.succ] at hs
    split at hs
    · split at hs
      · unfold Startup.afterLd at hs
        split at hs
        · split_ifs at hs <;> obtain rfl := Option.some.inj (Option.some.inj hs) <;>
            rcases hd with hd | hd <;> cases hd
        · cases hs
      · cases hs
    · cases hs
  | bar =>
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    unfold Startup.enterOf at hd
    rcases hd with hd | hd <;> split_ifs at hd
  | trap => simp [Startup.succ] at hs
  | enter r => simp [Startup.succ] at hs
  | _ =>
    simp only [Startup.succ, Option.some.injEq] at hs
    subst hs
    rcases hd with hd | hd <;> cases hd

/-- A startup state whose event is a read is the read-back. -/
private theorem site_rd {d : Startup.D} {e : Event} {a : Acc} {bs : List (Option Byte)}
    (hE : Startup.Ev L g d e) (hx : Startup.exitOf d = none)
    (hk : e.kind = .rd a bs) : d.site = .ld := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hE <;> rw [hk] at h <;> cases h
  | elect j => obtain ⟨_, _, -, h⟩ := hE; rw [hk] at h; cases h
  | allocSt => obtain ⟨col, -, h⟩ := hE; rw [hk] at h; cases h
  | ld => rfl
  | enter r => simp [Startup.exitOf] at hx
  | _ => (have h : e.kind = _ := hE); rw [hk] at h; cases h

/-- The first startup state is no store and no read-back. -/
private theorem not_init {k : Nat} {d : Startup.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (.inl d, n)))
    (hd : d.site = .allocSt ∨ d.site = .ld) : ∃ k0, k = k0 + 1 := by
  rcases k with _ | k0
  · rw [threadState_zero, thread_init] at hσ
    cases hσ
    rcases hd with hd | hd <;> cases hd
  · exact ⟨k0, rfl⟩

variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **A startup store of the allocation word is lane 0's.** -/
theorem wr_lane {h i pc : Nat} {a : Acc} {bs : List Byte} (_hh : h < L.threads)
    (he : X.get (h, i) = some ⟨pc, .wr a bs⟩) (hpc : StartupAt pc) : PTX.laneOf L h = 0 := by
  obtain ⟨d, n, hσ, hE, hx⟩ := ev_inl hp hX hFw he (fun f h => by cases h) hpc
  have hd := site_wr hE hx rfl
  rcases i with _ | i
  · rw [threadState_zero, thread_init] at hσ
    cases hσ
    cases hd
  · have hlt : i < (X.tr h).length := by
      have : i + 1 < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
      omega
    obtain ⟨d0, n0, -, hs⟩ := pred_inl (List.getElem?_eq_getElem hlt) hσ
    rcases succ_into hs (.inl hd) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hd] at h
    · by_contra hl
      simp only [hl, ↓reduceIte] at h
      cases h
    · cases h

/-- **A CTA's startup stores of the allocation word are one event**: lane 0 of warp 0 stores
once. -/
theorem wr_unique {h h' i i' pc pc' : Nat} {a a' : Acc} {bs bs' : List Byte}
    (hh : h < L.threads) (hh' : h' < L.threads) (hc : h / L.block = h' / L.block)
    (he : X.get (h, i) = some ⟨pc, .wr a bs⟩) (he' : X.get (h', i') = some ⟨pc', .wr a' bs'⟩)
    (hpc : StartupAt pc) (hpc' : StartupAt pc') : h = h' ∧ i = i' := by
  have hw := ((startup_mem hp hX hFw he hpc).1 a bs rfl).1
  have hw' := ((startup_mem hp hX hFw he' hpc').1 a' bs' rfl).1
  have hl := wr_lane hp hX hFw hh he hpc
  have hl' := wr_lane hp hX hFw hh' he' hpc'
  have hhh : h = h' := by
    have hb := hp.block
    simp only [warpOf, tidOf_eq hp] at hw hw'
    simp only [PTX.laneOf, hb] at hl hl'
    rw [hb] at hc
    omega
  subst hhh
  refine ⟨rfl, ?_⟩
  obtain ⟨d, n, hσ, hE, hx⟩ := ev_inl hp hX hFw he (fun f h => by cases h) hpc
  obtain ⟨d', n', hσ', hE', hx'⟩ := ev_inl hp hX hFw he' (fun f h => by cases h) hpc'
  have hd := site_wr hE hx rfl
  have hd' := site_wr hE' hx' rfl
  have hm : ∀ {x : Startup.D}, x.site = .allocSt → Startup.measure x = 29 := by
    intro x hx; simp [Startup.measure, hx, Startup.Site.rank]
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  have hlen' := (List.getElem?_eq_some_iff.mp he').1
  rcases Nat.lt_trichotomy i i' with hlt | heq | hlt
  · obtain ⟨d0, n0, hσ0, hle⟩ := chain hσ' hlen'.le hlt.le
    rw [hσ] at hσ0
    cases hσ0
    rw [hm hd, hm hd'] at hle
    omega
  · exact heq
  · obtain ⟨d0, n0, hσ0, hle⟩ := chain hσ hlen.le hlt.le
    rw [hσ'] at hσ0
    cases hσ0
    rw [hm hd, hm hd'] at hle
    omega

/-- **A read-back follows its thread's allocation request**: an earlier startup event of the
thread requests columns into the allocation word. -/
theorem rd_alloc {k : Nat} {a : Acc} {bs : List (Option Byte)} (_hg : g < L.threads)
    (he : X.get (g, k) = some ⟨92, .rd a bs⟩) : ∃ k' < k, ∃ pc grp n, StartupAt pc ∧
      X.get (g, k') = some ⟨pc, .tc (.resource grp (some (wsLoc L (g / L.block)
        Region.tmemWord.lo)) (.alloc n))⟩ := by
  obtain ⟨d, hT, hE, hx⟩ := startup_tmem hp hX hFw he (fun f h => by cases h) (by simp)
  have h1 : Tmem.Pair.tmemOps ((X.tr g).take k) = 1 := by
    obtain ⟨site, x1, x2⟩ := d
    cases site with
    | ld => exact hT.1
    | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hE <;> cases h
    | elect j => obtain ⟨_, _, -, h⟩ := hE; cases h
    | allocSt => obtain ⟨col, -, h⟩ := hE; cases h
    | enter r => simp [Startup.exitOf] at hx
    | _ => simp [Startup.Ev] at hE
  obtain ⟨x, hxm, hxop⟩ := List.countP_pos_iff.mp
    (show 0 < ((X.tr g).take k).countP Tmem.Pair.isTmemOp by
      unfold Tmem.Pair.tmemOps at h1; omega)
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxm
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hej : X.get (g, j) = some x := by
    have h := List.getElem?_eq_some_iff.mpr ⟨hj, hjx⟩
    rwa [List.getElem?_take_of_lt hjk] at h
  obtain ⟨d', n', hσ, -, -⟩ := ev_inl hp hX hFw he (fun f h => by cases h) (by simp)
  obtain ⟨d0, n0, hσ0, -⟩ := chain hσ (List.getElem?_eq_some_iff.mp he).1.le hjk.le
  obtain ⟨-, hxpc, hx0⟩ := startup_ev hp hX hej hσ0
  have hat : x.pc < 103 := by have := startup_pc_le hx0; omega
  obtain ⟨pcx, kx⟩ := x
  obtain ⟨c, rfl⟩ : ∃ c, kx = .tc c := by
    cases kx <;> simp [Tmem.Pair.isTmemOp] at hxop
    exact ⟨_, rfl⟩
  obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, c = .resource grp dst act := by
    cases c <;> simp [Tmem.Pair.isTmemOp] at hxop
    exact ⟨_, _, _, rfl⟩
  have hsh := startup_tmemShape hp hX hFw hej hat rfl
  have hle := V5.Core.countP_take_mono Tmem.Pair.isTmemOp (X.tr g) (Nat.succ_le_of_lt hjk)
  rw [List.take_add_one, show (X.tr g)[j]? = _ from hej, Option.toList_some,
    List.countP_append] at hle
  have h0 : Tmem.Pair.tmemOps ((X.tr g).take j) = 0 := by
    unfold Tmem.Pair.tmemOps at h1 ⊢
    simp [Tmem.Pair.isTmemOp] at hle
    omega
  rw [h0] at hsh
  obtain ⟨-, hc⟩ := startup_tc hp hX hFw hej hat rfl
  refine ⟨j, hjk, pcx, .one, 512, hat, ?_⟩
  rcases hc with hc | hc
  · rw [hej, hc]
  · cases hc
    cases hsh

/-- The state after a lane's allocation: lane 0's store, another lane's read-back. -/
private theorem after_alloc {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc} {f : Event}
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) (hpc : StartupAt pc)
    (hlen : (X.tr g).length = k + 1) (hn : VProgress.NextEv L kernel Assumptions.all m X g f) :
    ∃ d : Startup.D, Startup.Ev L g d f ∧ f.pc = d.site.pc ∧
      d.site = if PTX.laneOf L g = 0 then .allocSt else .ld := by
  obtain ⟨d0, n0, hσ0, hE0, hx0⟩ := ev_inl hp hX hFw ha (fun f h => by cases h) hpc
  obtain ⟨Y, hY, hpre, hf⟩ := hn
  obtain ⟨site, x1, x2⟩ := d0
  obtain rfl : site = .alloc := by
    cases site with
    | alloc => rfl
    | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hE0 <;> cases h
    | elect j => obtain ⟨_, _, -, h⟩ := hE0; cases h
    | allocSt => obtain ⟨col, -, h⟩ := hE0; cases h
    | ld => rcases hE0 with ⟨a, bs, h, -⟩ | ⟨f, h⟩ <;> cases h
    | enter r => simp [Startup.exitOf] at hx0
    | _ => simp [Startup.Ev] at hE0
  let d1 : Startup.D := ⟨if PTX.laneOf L g = 0 then .allocSt else .ld, x1, x2⟩
  have hσ : threadStateAt P L Y g (X.tr g).length =
      some (some (.inl d1, V5.SiteMachine.bump cls n0
        ⟨pc, .tc (.resource grp dst (.alloc n))⟩)) := by
    have hc : threadStateAt P L Y g (X.tr g).length =
        threadStateAt P L X g (X.tr g).length :=
      trace_state_congr (by rw [hpre, List.take_length])
    rw [hc, hlen,
      threadState_succ (P := P) (L := L) (show (X.tr g)[k]? = some _ from ha), hσ0]
    change (thread P L g).next (.inl ⟨.alloc, x1, x2⟩, n0)
      ⟨pc, .tc (.resource grp dst (.alloc n))⟩ = _
    rw [next_startup]
    have hs : Startup.succ L g ⟨.alloc, x1, x2⟩ ⟨pc, .tc (.resource grp dst (.alloc n))⟩ =
        some (some d1) := by
      simp only [Startup.succ, d1]
      split_ifs <;> rfl
    rw [hs]
    simp only [Option.map_some]
    rw [enterTable_none (selectRole_none.mpr (by
      simp only [startupEnter, Startup.exitOf, d1]; split_ifs <;> rfl))]
  obtain ⟨hE, hfpc, -⟩ := startup_ev hp hY hf hσ
  exact ⟨d1, hE, hfpc, rfl⟩

/-- **After the allocation**, lane 0's next event is at the store's pc 91, every other lane's at
the read-back's pc 92, a read or the fault of the read-back. -/
theorem alloc_after {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc} {f : Event}
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) (hpc : StartupAt pc)
    (hlen : (X.tr g).length = k + 1) (hn : VProgress.NextEv L kernel Assumptions.all m X g f) :
    f.pc = (if PTX.laneOf L g = 0 then 91 else 92) ∧
      (PTX.laneOf L g ≠ 0 → (∃ a bs, f.kind = .rd a bs) ∨ ∃ u, f.kind = .ub u) := by
  obtain ⟨d, hE, hfpc, hd⟩ := after_alloc hp hX hFw ha hpc hlen hn
  obtain ⟨site, x1, x2⟩ := d
  simp only at hd hfpc
  subst hd
  by_cases hl : PTX.laneOf L g = 0
  · simp only [hl, ↓reduceIte] at hfpc ⊢
    exact ⟨hfpc, fun h => (h rfl).elim⟩
  · simp only [hl, ↓reduceIte] at hE hfpc ⊢
    refine ⟨hfpc, fun _ => ?_⟩
    rcases hE with ⟨a, bs, h, -⟩ | ⟨u, h⟩
    · exact .inl ⟨a, bs, h⟩
    · exact .inr ⟨u, h⟩

/-- **Lane 0's next event after the allocation is the store of the word**: the allocated column
(below `2 ^ 16`) as four bytes, at pc 91. -/
theorem alloc_store {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc} {f : Event}
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) (hpc : StartupAt pc)
    (hlen : (X.tr g).length = k + 1) (hl : PTX.laneOf L g = 0)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g f) :
    ∃ col, col < 2 ^ 16 ∧
      f = ⟨91, .wr { loc := wsLoc L (g / L.block) Region.tmemWord.lo, size := 4 }
        (b32 col).toBytes⟩ := by
  obtain ⟨d, hE, hfpc, hd⟩ := after_alloc hp hX hFw ha hpc hlen hn
  obtain ⟨site, x1, x2⟩ := d
  simp only [hl, ↓reduceIte] at hd
  subst hd
  obtain ⟨col, hcol, hk⟩ := hE
  obtain ⟨fpc, fk⟩ := f
  simp only at hfpc hk
  subst hfpc hk
  exact ⟨col, hcol, rfl⟩

/-- **A startup store follows its thread's allocation**: the event before it is the request of
all 512 columns into the allocation word, at pc 91. -/
theorem wr_after_alloc {h i pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (h, i) = some ⟨pc, .wr a bs⟩) (hpc : StartupAt pc) :
    ∃ i0, i = i0 + 1 ∧ X.get (h, i0) = some ⟨91, .tc (.resource .one
      (some (wsLoc L (h / L.block) Region.tmemWord.lo)) (.alloc 512))⟩ := by
  obtain ⟨d, n, hσ, hE, hx⟩ := ev_inl hp hX hFw he (fun f h => by cases h) hpc
  have hd := site_wr hE hx rfl
  obtain ⟨i0, rfl⟩ := not_init hσ (.inl hd)
  have hlt : i0 < (X.tr h).length := by
    have : i0 + 1 < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
    omega
  obtain ⟨e0, he0⟩ : ∃ e0, (X.tr h)[i0]? = some e0 := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨d0, n0, hσ0, hs⟩ := pred_inl he0 hσ
  obtain ⟨hE0, hpc0, -⟩ := startup_ev hp hX he0 hσ0
  rcases succ_into hs (.inl hd) with ⟨h0, -⟩ | ⟨-, h⟩
  · obtain ⟨site, x1, x2⟩ := d0
    simp only at h0
    subst h0
    have hk : e0.kind = _ := hE0
    obtain ⟨pc0, k0⟩ := e0
    simp only at hk hpc0
    subst hk hpc0
    exact ⟨i0, rfl, he0⟩
  · rw [hd] at h
    cases h

/-- **Lane 0's read-back follows its store**: an earlier event of the thread is the store of the
allocation word at pc 91. -/
theorem rd_after_wr {k : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨92, .rd a bs⟩) (hl : PTX.laneOf L g = 0) :
    ∃ i < k, ∃ c v, X.get (g, i) = some ⟨91, .wr c v⟩ := by
  obtain ⟨d, n, hσ, hE, hx⟩ := ev_inl hp hX hFw he (fun f h => by cases h) (by simp)
  have hd := site_rd hE hx rfl
  obtain ⟨k0, rfl⟩ := not_init hσ (.inr hd)
  have hlt : k0 < (X.tr g).length := by
    have : k0 + 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    omega
  obtain ⟨e0, he0⟩ : ∃ e0, (X.tr g)[k0]? = some e0 := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨d0, n0, hσ0, hs⟩ := pred_inl he0 hσ
  obtain ⟨hE0, hpc0, -⟩ := startup_ev hp hX he0 hσ0
  rcases succ_into hs (.inr hd) with ⟨-, h⟩ | ⟨h0, -⟩
  · simp only [hl, ↓reduceIte, hd] at h
    cases h
  · obtain ⟨site, x1, x2⟩ := d0
    simp only at h0
    subst h0
    obtain ⟨col, -, hk⟩ := hE0
    obtain ⟨pc0, k0'⟩ := e0
    simp only at hk hpc0
    subst hk hpc0
    exact ⟨k0, by omega, _, _, he0⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The startup's named barrier

`barRow_startup`: a named-barrier event of the startup (below pc 103) is its `bar.sync 0` of the
whole CTA at pc 97 (the row `BarRow.Startup`); `startup_exit`: no startup event is `exit`. The
state behind the event is a startup state (`startup_at`) at the event's pc, and only the barrier
site's event is a barrier event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The startup's events by kind: a barrier event is the `bar.sync 0` at 97, and none is `exit`. -/
private theorem startup_kind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {kd : Kind} (he : X.get (g, k) = some ⟨pc, kd⟩)
    (hub : ∀ f, kd ≠ .ub f) (hpc : pc < 103) :
    (∀ id cnt md, kd = .bar id cnt md → pc = 97 ∧ kd = .bar 0 none .sync) ∧ kd ≠ .exit := by
  obtain ⟨⟨site, x1, x2⟩, _, hR, -, hev, hx, hpc'⟩ := RoleView.startup_at hp hX hFw he hub hpc
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> subst hk <;> simp
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hev
    subst hk
    simp
  | init n => simp only [Startup.Ev] at hev; subst hev; simp
  | allocSt =>
    obtain ⟨col, -, hk⟩ := hev
    subst hk
    simp
  | ld =>
    rcases hev with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · subst hk
      simp
    · exact absurd hk (hub f)
  | trap => exact absurd hev (hub _)
  | bar => exact ⟨fun _ _ _ _ => ⟨hpc', hev⟩, by simp only [Startup.Ev] at hev; simp [hev]⟩
  | enter r => simp [Startup.exitOf] at hx
  | fence | alloc | relinq => simp only [Startup.Ev] at hev; subst hev; simp

/-- **Row `BarRow.Startup`**: a barrier event of the startup is the `bar.sync 0` at 97. -/
theorem barRow_startup (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Startup P L X := by
  intro g k e _ he hpc hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨h97, hk⟩ := (startup_kind hp hX hFw he (fun _ h => by cases h) hpc).1 id cnt md rfl
    exact ⟨h97, hk⟩
  | _ => simp [Execution.isBar] at hb

/-- **No startup event is `exit`**: a thread's exit is at pc 103 or later. -/
theorem startup_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) : 103 ≤ pc := by
  by_contra h
  exact (startup_kind hp hX hFw he (fun _ h => by cases h) (by omega)).2 rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The startup's elections

Over the startup's events (no barrier-0 event before them):

* `startup_elect`: an election elects among the full warp, at pc 16 or 31;
* `startup_elect_warp0`: only warp 0 reaches them;
* `startup_won`: a lane that won the election at pc 31 initializes the first mbarrier of the
  order (`MbarFam.ofInit 0`) as its next event (or its next event is undefined behaviour). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- A startup event that is an election is fired from an election site, at its pc. -/
private theorem elect_site {d : Startup.D} {mk inst ld : Nat} (hev : Startup.Ev L g d e)
    (hk : e.kind = .elect mk inst ld) (hx : Startup.exitOf d = none) :
    ∃ j, d.site = .elect j ∧ e.pc = (Startup.Site.elect j).pc ∧ mk = 2 ^ 32 - 1 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | elect j =>
    obtain ⟨inst', ld', hpc, hk'⟩ := hev
    rw [hk] at hk'
    cases hk'
    exact ⟨j, rfl, hpc, rfl⟩
  | sh j =>
    exfalso
    fin_cases j <;> simp only [Startup.Ev] at hev <;> obtain ⟨r, ok, hk'⟩ := hev <;>
      rw [hk] at hk' <;> cases hk'
  | allocSt =>
    obtain ⟨col, -, hk'⟩ := hev
    rw [hk] at hk'; cases hk'
  | ld =>
    exfalso
    rcases hev with ⟨a, bs, hk', -⟩ | ⟨f, hk'⟩ <;> rw [hk] at hk' <;> cases hk'
  | enter r => simp [Startup.exitOf] at hx
  | init n => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev
  | fence => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev
  | alloc => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev
  | trap => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev
  | relinq => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev
  | bar => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev

/-- **The startup's elections elect among the full warp.** -/
theorem startup_elect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) {mk inst ld : Nat}
    (hk : e.kind = .elect mk inst ld) (h0 : ((X.tr g).take k).countP isBar0 = 0) :
    mk = 2 ^ 32 - 1 ∧ (e.pc = 16 ∨ e.pc = 31) := by
  obtain ⟨d, -, hev, hx⟩ := startup_view hp hX hFw he (fun f h => by rw [hk] at h; cases h) h0
  obtain ⟨j, -, hpc, hmk⟩ := elect_site hev hk hx
  refine ⟨hmk, ?_⟩
  rw [hpc]
  fin_cases j
  · exact .inl rfl
  · exact .inr rfl

/-- **A lane that won the second election initializes next.** -/
theorem startup_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) {mk inst : Nat}
    (hk : e.kind = .elect mk inst (PTX.laneOf L g)) (hpc : e.pc = 31)
    (h0 : ((X.tr g).take k).countP isBar0 = 0) {e' : Event}
    (he' : X.get (g, k + 1) = some e') :
    e'.kind = .mbInit (mbarLoc L (g / L.block) (MbarFam.ofInit 0)) (MbarFam.ofInit 0).count ∨
      ∃ f, e'.kind = .ub f := by
  by_cases hub : ∃ f, e'.kind = .ub f
  · exact .inr hub
  have hub' : ∀ f, e'.kind ≠ .ub f := fun f h => hub ⟨f, h⟩
  obtain ⟨⟨s, n⟩, hσ, hJ, hi, hev⟩ := ev_state hp hX hFw he (fun f h => by rw [hk] at h; cases h)
  have hb := state_count hσ .bar0
  simp only at hb
  rcases s with d | ⟨i | r, d'⟩
  · have hx : Startup.exitOf d = none := by
      have := hi.2
      simpa [selectRole, startupEnter] using this
    obtain ⟨j, hsite, hpcj, -⟩ := elect_site hev hk hx
    have hj : j = 1 := by
      fin_cases j
      · rw [hpc] at hpcj; cases hpcj
      · rfl
    subst hj
    obtain ⟨site, x1, x2⟩ := d
    simp only at hsite
    subst hsite
    have hnext := threadState_succ (P := P) (L := L) (X := X) (g := g) (k := k) he
    rw [hσ] at hnext
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    have hs : threadStateAt P L X g (k + 1) = some (some
        (.inl ⟨.init 0, x1, x2⟩,
          V5.SiteMachine.bump cls n ⟨pc, .elect mk inst (PTX.laneOf L g)⟩)) := by
      rw [hnext]
      simp [V5.SiteMachine.toMachine, Startup.succ, V5.SiteMachine.enter, selectRole,
        startupEnter, Startup.exitOf]
    obtain ⟨-, -, hev'⟩ := ev_shape_at hp hX hFw he' hub' hs
    exact .inl hev'
  · have h1 : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
    rw [hb] at h1
    exact absurd h0 (by simpa [cls] using Nat.pos_iff_ne_zero.mp h1)
  · exact hJ.elim

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The startup's mbarrier and barrier-0 rows

Over the events of a launched thread before which it passed no barrier-0 event (the startup's,
`startup_view`):

* `startup_mbInit`: an mbarrier initialization is the `j`-th of the order `MbarFam.ofInit`, at
  the family's object of the thread's CTA with its count, where `j` is the number of the thread's
  initializations before it;
* `startup_bar0`: an event on barrier 0 is `bar.sync 0` of the whole CTA, after `0` or all `23`
  initializations of the thread;

and every other startup event is neither (`kind_cases`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- The startup's events by kind: an initialization at its site with the count before it, the
barrier at its site, or an event of another kind. -/
private theorem kind_cases {d : Startup.D} {mi : Nat} (hev : Startup.Ev L g d e)
    (hJ : Startup.Ref d mi 0) (hx : Startup.exitOf d = none) :
    (∃ n : Fin 23, e.kind = .mbInit (mbarLoc L (g / L.block) (MbarFam.ofInit n))
        (MbarFam.ofInit n).count ∧ mi = n.val ∧ d.site = .init n) ∨
      (e.kind = .bar 0 none .sync ∧ (mi = 0 ∨ mi = 23)) ∨
      ((∀ l c, e.kind ≠ .mbInit l c) ∧ (∀ cnt md, e.kind ≠ .bar 0 cnt md) ∧
        ∀ l, ¬ MbarRow.Names e l) := by
  obtain ⟨site, x1, x2⟩ := d
  have other : ∀ k : Kind, e.kind = k → (∀ l c, k ≠ .mbInit l c) → (∀ cnt md, k ≠ .bar 0 cnt md) →
      (∀ pc l, ¬ MbarRow.Names ⟨pc, k⟩ l) →
      (∀ l c, e.kind ≠ .mbInit l c) ∧ (∀ cnt md, e.kind ≠ .bar 0 cnt md) ∧
        ∀ l, ¬ MbarRow.Names e l := by
    intro k hk h1 h2 h3
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    exact ⟨h1, h2, h3 pc⟩
  cases site with
  | sh j =>
    fin_cases j <;> simp only [Startup.Ev] at hev <;> obtain ⟨r, ok, hk⟩ := hev <;>
      exact .inr (.inr (other _ hk (by simp) (by simp) (by simp [MbarRow.Names])))
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hev
    exact .inr (.inr (other _ hk (by simp) (by simp) (by simp [MbarRow.Names])))
  | init n => exact .inl ⟨n, hev, hJ.1, rfl⟩
  | fence => exact .inr (.inr (other _ hev (by simp) (by simp) (by simp [MbarRow.Names])))
  | alloc => exact .inr (.inr (other _ hev (by simp) (by simp) (by simp [MbarRow.Names])))
  | allocSt =>
    obtain ⟨col, -, hk⟩ := hev
    exact .inr (.inr (other _ hk (by simp) (by simp) (by simp [MbarRow.Names])))
  | ld =>
    rcases hev with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · exact .inr (.inr (other _ hk (by simp) (by simp) (by simp [MbarRow.Names])))
    · exact .inr (.inr (other _ hk (by simp) (by simp) (by simp [MbarRow.Names])))
  | trap => exact .inr (.inr (other _ hev (by simp) (by simp) (by simp [MbarRow.Names])))
  | relinq => exact .inr (.inr (other _ hev (by simp) (by simp) (by simp [MbarRow.Names])))
  | bar => exact .inr (.inl ⟨hev, hJ.1⟩)
  | enter r => simp [Startup.exitOf] at hx

/-- **The startup's initializations.** -/
theorem startup_mbInit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) {l : Loc} {c : Nat}
    (hk : e.kind = .mbInit l c) (h0 : ((X.tr g).take k).countP isBar0 = 0) :
    ∃ j : Fin 23, l = mbarLoc L (g / L.block) (MbarFam.ofInit j) ∧ c = (MbarFam.ofInit j).count ∧
      ((X.tr g).take k).countP isMbInit = j.val := by
  obtain ⟨d, hJ, hev, hx⟩ := startup_view hp hX hFw he (fun f h => by rw [hk] at h; cases h) h0
  rcases kind_cases hev hJ hx with ⟨n, hk', hn, -⟩ | ⟨hk', -⟩ | ⟨h1, -, -⟩
  · rw [hk] at hk'
    cases hk'
    exact ⟨n, rfl, rfl, hn⟩
  · rw [hk] at hk'; cases hk'
  · exact absurd hk (h1 l c)

/-- **The startup's barrier-0 event** is `bar.sync 0` of the whole CTA, after `0` or `23`
initializations of the thread. -/
theorem startup_bar0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) {cnt : Option Nat} {mode : BarMode}
    (hk : e.kind = .bar 0 cnt mode) (h0 : ((X.tr g).take k).countP isBar0 = 0) :
    cnt = none ∧ mode = .sync ∧
      (((X.tr g).take k).countP isMbInit = 0 ∨ ((X.tr g).take k).countP isMbInit = 23) := by
  obtain ⟨d, hJ, hev, hx⟩ := startup_view hp hX hFw he (fun f h => by rw [hk] at h; cases h) h0
  rcases kind_cases hev hJ hx with ⟨n, hk', -⟩ | ⟨hk', hn⟩ | ⟨-, h2, -⟩
  · rw [hk] at hk'; cases hk'
  · rw [hk] at hk'
    cases hk'
    exact ⟨rfl, rfl, hn⟩
  · exact absurd hk (h2 cnt mode)

/-- **The startup names an mbarrier only by an initialization.** -/
theorem startup_mbarOf (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) {l : Loc} (hm : MbarRow.Names e l)
    (h0 : ((X.tr g).take k).countP isBar0 = 0) : ∃ c, e.kind = .mbInit l c := by
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨d, hJ, hev, hx⟩ := startup_view hp hX hFw he hub h0
  rcases kind_cases hev hJ hx with ⟨n, hk', -⟩ | ⟨hk', -⟩ | ⟨-, -, h3⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk'
    subst hk'
    exact ⟨_, by simp only [MbarRow.Names] at hm; rw [hm]⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk'
    subst hk'
    simp [MbarRow.Names] at hm
  · exact absurd hm (h3 l)

/-- **Row `MbarRow.Startup`**: a startup event (below pc 103) that names an mbarrier is the
thread's `j`-th initialization, of family `MbarFam.ofInit j` with its count, in warp 0. -/
theorem mbarRow_startup (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Startup P L X := by
  intro g k e l _ he hpc hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨d, _, hR, hW, hev, hx, -⟩ := RoleView.startup_at hp hX hFw he hub hpc
  rcases kind_cases hev hR hx with ⟨n, hk, hn, hs⟩ | ⟨hk, -⟩ | ⟨-, -, h3⟩
  · simp only [Startup.RefW, hs] at hW
    obtain ⟨-, -, -, hw0⟩ := hW
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp only [MbarRow.Names] at hm
    exact ⟨hw0, n, hn.symm, hm, by rw [hm]⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  · exact absurd hm (h3 l)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The startup's events are no undefined behaviour

`startup_noUb`: an event fired from a startup state of a followed lane is no undefined behaviour,
and the machine stops at it only if it is an exit. The startup's states are strict
(`startup_ev`'s strict thread machine), so the event is its site's event, with the site's shape
(`Startup.shape`):

* the `ld` at pc 92 reads the shared word at byte 222752 of the CTA's window, 4-aligned and in
  the window (`sharedBase_lt`, `ldSharedSym_ok`), so its template is no fault;
* the `trap` at pc 95 is no state of a lane whose read-back read the bytes of `b32 0`
  (`hrd`, the row `AllocRead`): that read goes on to the relinquishment (`Startup.succ`);
* every other site's shape is no undefined behaviour, and every event of its shape has a
  successor. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The certified read-back template is a read at the aligned workspace address. -/
private theorem ld_not_ub (hp : Pre P L m) {t : TState} {ins : Instr}
    (hc : kernel.code[92]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [Startup.readbackTmpl hp hc]
  intro h
  cases h

/-- The successor of a startup site other than the read-back, the `trap` and the exits exists
for every event of the site's shape. -/
private theorem succ_ne {d : Startup.D} {e : Event} (hE : Startup.Ev L g d e)
    (h1 : d.site ≠ .ld) (h2 : d.site ≠ .trap) (h3 : ∀ r, d.site ≠ .enter r) :
    Startup.succ L g d e ≠ none := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    fin_cases j <;> obtain ⟨r, ok, hk⟩ := hE <;>
      simp only [Startup.succ, hk, Startup.word32] <;> split <;> simp
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hE
    fin_cases j <;> simp only [Startup.succ, hk] <;> simp
  | ld => exact absurd rfl h1
  | trap => exact absurd rfl h2
  | enter r => exact absurd rfl (h3 r)
  | _ => simp [Startup.succ]

/-- The shape of a startup site other than the read-back is no undefined behaviour. -/
private theorem ev_ne_ub {d : Startup.D} {e : Event} (hE : Startup.Ev L g d e)
    (h1 : d.site ≠ .ld) (h2 : d.site ≠ .trap) (h3 : ∀ r, d.site ≠ .enter r) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hE <;> simp [hk]
  | elect j => obtain ⟨inst, ld, -, hk⟩ := hE; simp [hk]
  | allocSt => obtain ⟨col, -, hk⟩ := hE; simp [hk]
  | ld => exact absurd rfl h1
  | trap => exact absurd rfl h2
  | enter r => exact absurd rfl (h3 r)
  | init n => have hk : e.kind = _ := hE; simp [hk]
  | fence => have hk : e.kind = _ := hE; simp [hk]
  | alloc => have hk : e.kind = _ := hE; simp [hk]
  | relinq => have hk : e.kind = _ := hE; simp [hk]
  | bar => have hk : e.kind = _ := hE; simp [hk]

/-- **The read-back of `b32 0` goes to the relinquishment.** -/
private theorem succ_ld_zero (d : Startup.D) (hd : d.site = .ld) (a : Acc) :
    Startup.succ L g d ⟨92, .rd a ((b32 0).toBytes.map some)⟩ =
      some (some { d with site := .relinq }) := by
  obtain ⟨site, x1, x2⟩ := d
  simp only at hd
  subst hd
  simp only [Startup.succ]
  have hz : rebuild 3 ((b32 0).toBytes.map some) = .ok (b32 0) :=
    PTX.V5.Core.rebuild_b32 0
  rw [hz]
  simp only [Startup.afterLd, Startup.ldWord, b32]
  rfl

/-- Only the read-back's successor is the `trap`. -/
private theorem succ_trap {d0 d : Startup.D} {e : Event}
    (hs : Startup.succ L g d0 e = some (some d)) (ht : d.site = .trap) : d0.site = .ld := by
  obtain ⟨s0, y1, y2⟩ := d0
  obtain ⟨s, z1, z2⟩ := d
  simp only at ht
  subst ht
  cases s0 with
  | ld => rfl
  | sh j =>
    fin_cases j
    · simp only [Startup.succ, Startup.word32] at hs
      split at hs
      · split at hs <;> simp_all
      · simp_all
    · simp only [Startup.succ, Startup.word32] at hs
      split at hs
      · split at hs
        · split_ifs at hs <;> simp_all
        · simp_all
      · simp_all
  | elect j =>
    fin_cases j
    · simp only [Startup.succ] at hs
      split at hs <;> simp_all
    · simp only [Startup.succ] at hs
      split at hs
      · split_ifs at hs <;> simp_all
      · simp_all
  | init n =>
    simp only [Startup.succ, Option.some.injEq, Startup.D.mk.injEq] at hs
    unfold Startup.initSucc at hs
    split_ifs at hs <;> simp at hs
  | alloc =>
    simp only [Startup.succ, Option.some.injEq] at hs
    split_ifs at hs <;> simp at hs
  | bar =>
    simp only [Startup.succ, Startup.enterOf, Option.some.injEq] at hs
    split_ifs at hs <;> simp at hs
  | _ => simp [Startup.succ] at hs

/-- A startup state's predecessor is a startup state of the same lane. -/
private theorem pred_start {k : Nat} {e : Event} {d : Startup.D} {n : Cls → Nat}
    (he : (X.tr g)[k]? = some e)
    (hσ : threadStateAt P L X g (k + 1) = some (some (.inl d, n))) :
    ∃ d0 n0, threadStateAt P L X g k = some (some (.inl d0, n0)) ∧
      Startup.succ L g d0 e = some (some d) := by
  rw [threadState_succ (P := P) (L := L) he] at hσ
  rcases h : threadStateAt P L X g k with _ | _ | ⟨s, n0⟩ <;> rw [h] at hσ
  · cases hσ
  · cases hσ
  · change (thread P L g).next (s, n0) e = _ at hσ
    rcases s with d0 | ⟨i, d'⟩
    · obtain ⟨b', hb, hs'⟩ := role_next_start (R := threadParts P L g) hσ
      refine ⟨d0, n0, rfl, ?_⟩
      change Startup.succ L g d0 e = some (some b') at hb
      unfold V5.SiteMachine.enter at hs'
      split at hs'
      · cases hs'
      · cases hs'
        exact hb
    · obtain ⟨s', -, hs'⟩ := role_next_role (R := threadParts P L g) hσ
      cases hs'

/-- **The startup's events are no undefined behaviour**, given that every read at pc 92 reads
`b32 0`: an event fired from a startup state of a followed lane. -/
theorem startup_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hrd : ∀ g k a bs, X.get (g, k) = some ⟨92, .rd a bs⟩ → bs = (b32 0).toBytes.map some)
    (g k : Nat) (e : Event) (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .startup) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  cases hr with
  | startup d n =>
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := startup_fired_prefix hp hX he hσ
  have hev := Startup.shape hp hat hi.1 hc hf
  have hpc : e.pc = d.site.pc := EventFrame.fires_source_pc hf
  have hx : startupEnter P L g d = none := by simpa [startupEnter] using hi.2
  have hx' : ∀ r, d.site ≠ .enter r := fun r hs => by
    simp [startupEnter, Startup.exitOf, hs] at hx
  have hnext : StopsAt P L X g k → Startup.succ L g d e = none := fun hs => by
    have h1 := stopsAt_iff.mp hs
    rw [threadState_succ (P := P) (L := L) (show (X.tr g)[k]? = some e from he), hσ] at h1
    change (thread P L g).next (.inl d, n) e = none at h1
    rw [next_startup] at h1
    simpa using h1
  obtain ⟨site, x1, x2⟩ := d
  by_cases hld : site = .ld
  · subst hld
    have hnu : ∀ f, e.kind ≠ .ub f := fun f hk => ld_not_ub hp hc f (V5.Core.fires_ub hf hk)
    refine ⟨hnu, fun hs => absurd (hnext hs) ?_⟩
    rcases hev with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · obtain ⟨pc, kd⟩ := e
      simp only at hk hpc
      subst hk
      have hpc' : pc = 92 := hpc
      subst hpc'
      rw [hrd g k a bs he]
      rw [succ_ld_zero (g := g) _ rfl a]
      simp
    · exact absurd hk (hnu f)
  by_cases htr : site = .trap
  · subst htr
    exfalso
    have hk : e.kind = .ub .trap := hev
    cases k with
    | zero =>
      rw [threadState_zero] at hσ
      cases hσ
    | succ j =>
      have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[j + 1]? = some e from he)).1
      obtain ⟨ej, hej⟩ : ∃ ej, (X.tr g)[j]? = some ej :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨d0, n0, hσ0, hs0⟩ := pred_start hej hσ
      obtain ⟨hE0, hpc0, -⟩ := startup_ev hp hX (show X.get (g, j) = some ej from hej) hσ0
      have hl0 := succ_trap hs0 rfl
      obtain ⟨site0, y1, y2⟩ := d0
      simp only at hl0
      subst hl0
      rcases hE0 with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
      · obtain ⟨pc, kd⟩ := ej
        simp only at hk hpc0
        subst hk
        have hpc' : pc = 92 := hpc0
        subst hpc'
        rw [hrd g j a bs hej, succ_ld_zero (g := g) _ rfl a] at hs0
        simp at hs0
      · simp [Startup.succ, hk] at hs0
  · have hn1 := ev_ne_ub hev hld htr hx'
    exact ⟨hn1, fun hs => absurd (hnext hs) (succ_ne hev hld htr hx')⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
