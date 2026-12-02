-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Lemmas.V5.Frame
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Sound
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Continuations
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Table
public import Lemmas.Kernel.Goals
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.V5.Progress.Warp
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- The roles of the thread machine (warpgroup 1's head and idle code are one). -/
inductive RoleId where
  | startup | wg1 | mma | tma | index | dequant | wg0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A lane at a thread state of a class

The classes of the thread machine's states a pending lane can be at, by name only (their bodies
are `Common/PendAtView.lean`'s, as `Follow`'s): the machine follows the lane's trace to a state
at a warp collective with a static part (`PendAtColl`), or to a state of the thread machine's
invariant at a given pc (`PendAtPc`). The steps of a pending lane at such a state are stated with
them, so that a lane is described without a next event (`Common/Export/NextAll.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **The lane's machine is at a warp collective with a static part** after the lane's whole
trace. -/
@[expose]
def PendAtColl (P : Params) (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∃ σ : (thread P L g).D, threadStateAt P L X g (X.tr g).length = some (some σ) ∧
    ∃ ins, kernel.code[(thread P L g).pc σ]? = some ins ∧ CollIns ins

/-- **The lane's machine is at the instruction at `pc`**, at a state that meets the thread
machine's invariant, after the lane's whole trace. -/
@[expose]
def PendAtPc (P : Params) (L : Launch) (X : Execution) (g pc : Nat) : Prop :=
  ∃ σ : (thread P L g).D, threadStateAt P L X g (X.tr g).length = some (some σ) ∧
    (thread P L g).inv σ ∧ (thread P L g).pc σ = pc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The bodies of the lane's state classes

For a role's export (or `Common/`) that opens `PendAtColl` or `PendAtPc` (it reads the body
through `import all`, which only `Common/` may use). Files above `Common/` do not import this
file. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

theorem pendAtColl_iff {P : Params} {L : Launch} {X : Execution} {g : Nat} :
    PendAtColl P L X g ↔ ∃ σ : (thread P L g).D,
      threadStateAt P L X g (X.tr g).length = some (some σ) ∧
        ∃ ins, kernel.code[(thread P L g).pc σ]? = some ins ∧ CollIns ins :=
  Iff.rfl

theorem pendAtPc_iff {P : Params} {L : Launch} {X : Execution} {g pc : Nat} :
    PendAtPc P L X g pc ↔ ∃ σ : (thread P L g).D,
      threadStateAt P L X g (X.tr g).length = some (some σ) ∧
        (thread P L g).inv σ ∧ (thread P L g).pc σ = pc :=
  Iff.rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The role of a state of the thread machine, by constructor

`InRole P L g r σ`: the thread machine's state `σ` is a state of role `r` (the startup, warpgroup
1's head and idle code, the MMA, TMA and index warps, warpgroups 2 and 0). It is the body of
`AliveIn` (`Common/NoUbView.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The role a state of the thread machine is in. -/
inductive InRole (P : Params) (L : Launch) (g : Nat) :
    RoleId → (thread P L g).D → Prop
  | startup (d : (startupCode P L g).D) (n : Cls → Nat) : InRole P L g .startup (.inl d, n)
  | head (s : Wg1.Site) (n : Cls → Nat) :
      InRole P L g .wg1 (.inr ⟨.inl .wg1, .inl s⟩, n)
  | idle (s : IdleSite) (n : Cls → Nat) :
      InRole P L g .wg1 (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n)
  | mma (d : (mmaCode P L g).D) (n : Cls → Nat) :
      InRole P L g .mma (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)
  | tma (d : (tmaCode P L g).D) (n : Cls → Nat) :
      InRole P L g .tma (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)
  | index (d : (indexCode P L g).D) (n : Cls → Nat) :
      InRole P L g .index (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)
  | dequant (d : (dequantCode P L g (warpW L g)).D) (n : Cls → Nat) :
      InRole P L g .dequant (.inr ⟨.inl .dequant, d⟩, n)
  | wg0 (d : (wg0Code P L g (warpW L g)).D) (n : Cls → Nat) :
      InRole P L g .wg0 (.inr ⟨.inl .wg0, d⟩, n)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The vocabulary of the undefined-behaviour leaves

The lane's state before an event, by role, and the machine's death after the event, named without
the state: `RoleId` lists the roles of the thread machine, `AliveIn P L X g k r` says the thread's
machine is at a state of role `r` before its `k`-th event, `StopsAt` that it stops at that event.
`NoUbLeaf` is the obligation a role owes `Safe.noUb`: an event fired from a state of the role is no
undefined behaviour (`safe`), and the machine stops at it only if it is an exit (`live`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The thread's machine is at a state of role `r` before event `k`.** -/
@[expose]
def AliveIn (P : Params) (L : Launch) (X : Execution) (g k : Nat) (r : RoleId) :
    Prop :=
  ∃ σ, threadStateAt P L X g k = some (some σ) ∧ InRole P L g r σ

/-- **The thread's machine stops at event `k`** (it has no successor state). -/
@[expose]
def StopsAt (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  threadStateAt P L X g (k + 1) = none

/-- **What a role owes `Safe.noUb`**: an event of a followed lane, fired from a state of the
role, is no undefined behaviour, and the machine stops at it only if it is an exit. -/
@[expose]
def NoUbLeaf (P : Params) (L : Launch) (m : Mem0) (r : RoleId) : Prop :=
  Pre P L m → ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X →
    ∀ g k e, X.get (g, k) = some e → AliveIn P L X g k r →
      (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem thread_next_hsh_idx {n : Cls → Nat} {e : Event} {σ' : (thread P L g).D}
    {d' : Index.D} {n' : Cls → Nat}
    (h : (thread P L g).next (hshState P L g n) e = some (some σ'))
    (hσ' : σ' = idxState P L g d' n') : d' = ofC (ixFirst P L g) := by
  obtain ⟨h1, h2⟩ := thread_counted_next_some h
  rw [V5.SiteMachine.branch_next_inr] at h1
  rw [threadPart_next] at h1
  change Option.map (Option.map fun a => .inr ⟨Sum.inl Entry.wg1, a⟩)
    ((wg1Loop P L g).next (.inl Wg1.Site.hsh) e) = some (some σ'.1) at h1
  rw [V5.SiteMachine.loop_next_inl] at h1
  dsimp only [Wg1.headSiteMachine] at h1
  simp only [Wg1.succ] at h1
  split at h1
  · rename_i md av bv cv recv ok hk
    simp only [Wg1.dispatch] at h1
    rw [hσ'] at h1
    split at h1
    · rename_i x
      split at h1
      · by_cases hg : subOk L g SubEntry.index = true
        · simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel, hg] at h1
          exact h1.symm
        · simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel, hg] at h1
      · split at h1
        · simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel] at h1
          obtain ⟨h1, -⟩ := h1
          by_cases hg : subOk L g SubEntry.tma = true <;> simp [hg] at h1
        · split at h1
          · simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel] at h1
            obtain ⟨h1, -⟩ := h1
            by_cases hg : subOk L g SubEntry.idle = true <;> simp [hg] at h1
          · simp [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel] at h1
            obtain ⟨h1, -⟩ := h1
            by_cases hg : subOk L g SubEntry.mma = true <;> simp [hg] at h1
    · simp at h1
  · simp at h1

/-- The main cache's block count of the lane's length word is the data's. -/
theorem nMain_lane (hp : Pre P L m) {c : IxCtl} (h0 : c.l0 = lenWA P L (g / L.block)) :
    nMain c.l0 = FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) := by
  obtain ⟨hwa, -, -, hle, -⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hwa hle
  rw [h0, hwa]
  exact nMain_val (by have := hp.topkAdd63Lt; omega)

/-- **A pair load's payload is the word of its position**: the lane's row at the position the
state's block, site and element name. -/
theorem ix_ldPay (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {d : Index.D} {n : Cls → Nat} {k i : Nat} {pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .nc a bs⟩)
    (hσ : threadStateAt P L X g k = some (some (idxState P L g d n)))
    (hct : Ctr P L g d.site d.c i) (hld : isLd d.site = true) :
    rebuild 3 bs = .ok (.bits 32 (ixLdWord P L g d i)) := by
  obtain ⟨σ, hσ', hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he (fun fl h => by cases h)
  rw [hσ] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  have hpc4 : pc = 2403 ∨ pc = 2429 ∨ pc = 2501 ∨ pc = 2517 := by
    have hp' : pc = d.site.pc := hpcσ
    obtain ⟨site, el, ac, c⟩ := d
    cases site <;> simp [isLd, IxSite.pc] at hld hp' ⊢ <;> omega
  obtain ⟨d', n', i', heq, -, hpd, hEv, hel, -, -, h0, h1⟩ :=
    pair_state hp hX he hpc4 hσ hJ hi hev hpcσ
  obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by
    simp only [idxState, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      at heq
    exact ⟨heq.1, heq.2⟩
  have hM := nMain_lane hp h0
  obtain ⟨site, el, ac, c⟩ := d
  dsimp only at hpd hel hct h0 h1 hM ⊢
  cases site <;> simp [isLd] at hld
  · have hpc : pc = 2403 := by simpa [IxSite.pc] using hpd.symm
    obtain ⟨b, -, hb0, -, hlt, hsz, hloc⟩ := main_pair_core hp hpd hEv hel hct h0 (Or.inl hpc)
    rw [main_pair_word hp hX he (Or.inl hpc) hlt hsz hloc]
    have e : 64 * b + 2 * (tidOf L g % 32) + el = lane2 L g + el := by
      simp [lane2, hb0 hpc]
    simp only [ixLdWord, ixWdM, b32, e]
  · have hpc : pc = 2429 := by simpa [IxSite.pc] using hpd.symm
    obtain ⟨b, -, -, hb1, hlt, hsz, hloc⟩ := main_pair_core hp hpd hEv hel hct h0 (Or.inr hpc)
    rw [main_pair_word hp hX he (Or.inr hpc) hlt hsz hloc]
    have e : 64 * b + 2 * (tidOf L g % 32) + el = 64 * (i + 1) + lane2 L g + el := by
      simp [lane2, hb1 hpc]
    simp only [ixLdWord, ixWdM, b32, e]
  · have hpc : pc = 2501 := by simpa [IxSite.pc] using hpd.symm
    obtain ⟨b, -, hb0, -, hlt, hsz, hloc⟩ :=
      extra_pair_core hp hpd hEv hel hct h0 h1 (Or.inl hpc)
    rw [extra_pair_word hp hX he (Or.inl hpc) hlt hsz hloc]
    have e : 64 * b + 2 * (tidOf L g % 32) + el = lane2 L g + el := by
      simp [lane2, hb0 hpc]
    simp only [ixLdWord, ixWdX, b32, e]
  · have hpc : pc = 2517 := by simpa [IxSite.pc] using hpd.symm
    obtain ⟨b, -, -, hb1, hlt, hsz, hloc⟩ :=
      extra_pair_core hp hpd hEv hel hct h0 h1 (Or.inr hpc)
    rw [extra_pair_word hp hX he (Or.inr hpc) hlt hsz hloc]
    have hb := hb1 hpc
    rw [← hM] at hb
    have e : 64 * b + 2 * (tidOf L g % 32) + el =
        64 * (i + 1 - nMain c.l0) + lane2 L g + el := by
      simp only [lane2]; omega
    simp only [ixLdWord, ixWdX, b32, e]

/-- **The index warp's pair words** at every state of an index lane: the loops' counters are in
a block `i` of the lane's row and the pair words are the words of its positions. -/
theorem ix_val (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) :
    ∀ {k : Nat} {d : Index.D} {n : Cls → Nat},
      threadStateAt P L X g k = some (some (idxState P L g d n)) →
      ∃ i, Ctr P L g d.site d.c i ∧ IxV P L g d i := by
  intro k
  induction k with
  | zero =>
    intro d n h
    rw [threadState_zero] at h
    have h1 := congrArg Prod.fst (Option.some.inj (Option.some.inj h))
    exact (enter_top_ne_index (s := (startupCode P L g).init) h1).elim
  | succ k ih =>
    intro d n h
    cases hg : (X.tr g)[k]? with
    | none =>
      have hl : (X.tr g).length ≤ k := List.getElem?_eq_none_iff.mp hg
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at h
      exact ih h
    | some f =>
      rw [threadState_succ (P := P) (L := L) hg] at h
      cases hs : threadStateAt P L X g k with
      | none => simp [hs] at h
      | some o =>
        rw [hs] at h
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at h
        | some σ0 =>
          rcases next_into_index h rfl with ⟨d0, n0, rfl⟩ | ⟨n0, rfl⟩
          · obtain ⟨i, hct, hV⟩ := ih hs
            obtain ⟨d3, n', hsucc, heq⟩ := thread_next_index h
            obtain ⟨rfl, -⟩ : d = d3 ∧ n = n' := by
              simp only [idxState, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
                true_and] at heq
              exact ⟨heq.1, heq.2⟩
            have hel := (ix_ok hp hX hs d0 n0 rfl).2.1
            refine ixv_step hp hel hct hV (fun ac bs hk hld => ?_) hsucc
            have hget : X.get (g, k) = some ⟨f.pc, .nc ac bs⟩ := by
              obtain ⟨pc', kd⟩ := f
              simp only at hk
              subst hk
              exact hg
            exact ix_ldPay hp hX hFw hget hs hct hld
          · obtain rfl := thread_next_hsh_idx h rfl
            exact ⟨0, ctr_first hp g, ixv_vac (vac_ixFirst P L g)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The TMA lane's main-cache test is the block count's

The TMA lane's map choice `isMain d = (block < nmain l0)` (`Tma/Machine.lean`) and the index
warp's block count `ixNmain l0` are the same word: for the lane's length word `lenWA` the main
cache's blocks are `numOrigBlocks (topkLen)`, so a TMA block `r` is a main one iff `r` is below
them (`tma_isMain`). For the TMA role's gather exports. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The unsigned comparison of two small words. -/
theorem scmp_lt_u_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp .lt .u (W a) (W b) = decide (a < b) := by
  simp only [scmp, PTX.compare, r32_W ha, r32_W hb, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show b < 2 ^ 64 by omega)]
  simp

/-- **A TMA block is a main one iff it is below the main cache's blocks.** -/
theorem tma_isMain (hp : Pre P L m) {d : Tma.D} (h0 : d.l0 = lenWA P L (g / L.block))
    (hL : Tma.LoopOk d) :
    Tma.isMain d = decide (d.cnt.toNat <
      FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) := by
  obtain ⟨-, -, hR, hr, hc, -⟩ := hL
  have hM := nMain_lane hp (c := { l0 := d.l0 }) h0
  have hb := (Index.nMain_bnd d.l0).2.1
  have hn : Tma.nmain d.l0 = W (Index.nMain d.l0) := (eq_W _ : ixNmain d.l0 = _)
  have hr32 : d.cnt.toNat < 2 ^ 32 := by omega
  unfold Tma.isMain
  rw [hn, eq_W d.cnt, scmp_lt_u_W hr32 (by omega)]
  simp only [toNat_W (show d.cnt.toNat < 2 ^ 64 by omega)]
  have : Index.nMain d.l0 = FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) := hM
  rw [this]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The warp collectives of the thread machine

A thread state at a warp collective (`CollAt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- A thread state at a warp collective. -/
@[expose]
def CollAt (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  ∃ ins, kernel.code[(thread P L g).pc σ]? = some ins ∧ CollIns ins

/-- **The static part of a state's collective**: the instruction's at its pc. -/
@[expose]
def collS (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : V5.Progress.CollShape :=
  pcShape ((thread P L g).pc σ)

/-- **The static part of a state at a shuffle with immediate operands** is its instruction's. -/
theorem shapeAt_shfl {P : Params} {L : Launch} {g : Nat} {σ : (thread P L g).D} {md : ShflMode}
    {b c : Nat} {ins : Instr} (hi : kernel.code[(thread P L g).pc σ]? = some ins)
    (ho : VProgress.opShape ins.op = some (.shfl md b c)) :
    VProgress.ShapeAt ⟨threadSite P L, time P L⟩ (collS P L) g σ := by
  have hS : collS P L g σ = .shfl md b c := by simp [collS, pcShape, hi, ho]
  refine ⟨by rw [hS]; trivial, fun t ins' hAt hinv hi' => ?_⟩
  change kernel.code[(threadSite P L g).pc σ]? = some ins' at hi'
  rw [threadSite_pc (P := P) (L := L) (g := g) σ, hi] at hi'
  have hii := (Option.some.inj hi').symm
  subst hii
  refine ⟨?_, ?_⟩
  · cases hop : ins'.op <;> rw [hop] at ho <;> simp only [VProgress.opShape, reduceCtorEq] at ho
    rfl
  · rw [hS]
    exact VProgress.warpOp_tmpl ho

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Every named-barrier event, by role

`BarRows P L X` bundles the named-barrier rows of all roles (`Iface/Sync.lean`) and the
dispatch's `BarRow.Place`; each field is the row its producer lane proves (Startup, Wg1, Tma,
Index, Place: lane A; Mma: lane B; Dequant: lane D; Wg0: lane W1).

`bar_use`: every barrier event of a launched lane is one of the uses of its role's row
(`BarUse`), with the role's lane and pc condition. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **The named-barrier rows of every role.** -/
structure BarRows (P : Params) (L : Launch) (X : Execution) : Prop where
  startup : BarRow.Startup P L X
  wg0 : BarRow.Wg0 P L X
  wg1 : BarRow.Wg1 P L X
  mma : BarRow.Mma P L X
  tma : BarRow.Tma P L X
  index : BarRow.Index P L X
  dequant : BarRow.Dequant P L X
  place : BarRow.Place P L X

/-- **The barrier uses of event `e` of lane `g`**, by role. -/
inductive BarUse (L : Launch) (g : Nat) (e : Event) : Prop where
  | startup (hw : MbarRow.StartupAt e.pc) (hpc : e.pc = 97) (h : BarRow.Cta e)
  | wg0 (hw : MbarRow.Wg0At L g e.pc) (h : BarRow.Wg0Use L g e)
  | wg1 (hw : MbarRow.Wg1At L g e.pc) (h : BarRow.Everyone e 2604)
  | mma (hw : MbarRow.MmaAt L g e.pc) (h : BarRow.Everyone e 2160)
  | tma (hw : MbarRow.TmaAt L g e.pc) (h : BarRow.Everyone e 2330)
  | index (hw : MbarRow.IndexAt L g e.pc) (h : BarRow.Everyone e 2585)
  | dequant (hw : MbarRow.DequantAt L g e.pc) (h : BarRow.Everyone e 3610)

/-- **Every barrier event is one of its role's row.** -/
theorem bar_use {P : Params} {L : Launch} {X : Execution} (hR : BarRows P L X) {g k : Nat}
    {e : Event} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hb : Execution.isBar e = true) : BarUse L g e := by
  rcases hR.place hg he hb with h | h | h | h | h | h | h
  · obtain ⟨hpc, hc⟩ := hR.startup hg he h hb
    exact .startup h hpc hc
  · exact .wg0 h (hR.wg0 hg he h hb)
  · exact .wg1 h (hR.wg1 hg he h hb)
  · exact .mma h (hR.mma hg he h hb)
  · exact .tma h (hR.tma hg he h hb)
  · exact .index h (hR.index hg he h hb)
  · exact .dequant h (hR.dequant hg he h hb)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Every mbarrier use, by role

`MbarRows P L X` bundles the mbarrier rows of all roles (`Iface/Sync.lean`) and the
dispatch's `MbarRow.Place`; each field is the row its producer lane proves (Startup, Wg1, Tma,
Index, Place: lane A; Mma: lane B; Dequant: lane D; Wg0: lane W1), so a lane discharges its field
and no statement above changes.

`mbar_use`: every event of a launched lane that names an mbarrier is one of the uses of its
role's row (`MbarUse`), with the role's lane and pc condition. A theorem about who touches an
object takes the cases of `MbarUse` and compares the families. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **The mbarrier rows of every role.** -/
structure MbarRows (P : Params) (L : Launch) (X : Execution) : Prop where
  startup : MbarRow.Startup P L X
  wg1 : MbarRow.Wg1 P L X
  mma : MbarRow.Mma P L X
  tma : MbarRow.Tma P L X
  index : MbarRow.Index P L X
  dequant : MbarRow.Dequant P L X
  wg0 : MbarRow.Wg0 P L X
  place : MbarRow.Place P L X

/-- **The mbarrier uses of event `e` of lane `g` at index `k` on `l`**, by role. -/
inductive MbarUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | startup (hw : MbarRow.StartupAt e.pc) (h : MbarRow.StartupUse L X g k e l)
  | wg0 (hw : MbarRow.Wg0At L g e.pc) (h : MbarRow.Wg0Use L X g k e l)
  | mma (hw : MbarRow.MmaAt L g e.pc) (h : MbarRow.MmaUse L X g k e l)
  | tma (hw : MbarRow.TmaAt L g e.pc) (h : MbarRow.TmaUse L X g k e l)
  | index (hw : MbarRow.IndexAt L g e.pc) (h : MbarRow.IndexUse L X g k e l)
  | dequant (hw : MbarRow.DequantAt L g e.pc) (h : MbarRow.DequantUse L X g k e l)

/-- **Every mbarrier use is one of its role's row.** -/
theorem mbar_use {P : Params} {L : Launch} {X : Execution} (hR : MbarRows P L X) {g k : Nat}
    {e : Event} {l : Loc} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hm : MbarRow.Names e l) : MbarUse L X g k e l := by
  rcases hR.place hg he hm with h | h | h | h | h | h | h
  · exact .startup h (hR.startup hg he h hm)
  · exact .wg0 h (hR.wg0 hg he h hm)
  · exact (hR.wg1 hg he h hm).elim
  · exact .mma h (hR.mma hg he h hm)
  · exact .tma h (hR.tma hg he h hm)
  · exact .index h (hR.index hg he h hm)
  · exact .dequant h (hR.dequant hg he h hm)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Every startup event is its site's event

The thread machine follows a thread through a final undefined behaviour at any state
(`threadSite_sound`), so its trace alone does not place an event at a startup state on the startup's
site. The inline V5 prefix follows exactly the startup sites, through the startup's final event.
It recovers the event template at a startup site, including its fault alternative. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The startup prefix follows its sites until the role handoff. -/
@[expose, reducible]
def startupPrefix (L : Launch) (g : Nat) : V5.SiteMachine .inline kernel Assumptions.all L g :=
  { Startup.siteMachine L g with
    inv d := (Startup.siteMachine L g).inv d ∧ Startup.exitOf d = none
    next d e := ((Startup.siteMachine L g).next d e).map
      (Option.filter fun d' => (Startup.exitOf d').isNone) }

theorem startupPrefix_sound (hp : Pre P L m) : (startupPrefix L g).Sound := by
  refine ⟨?_, fun d => ?_⟩
  · obtain ⟨t, ht, ha, hi⟩ := Startup.start (g := g) hp
    exact ⟨t, ht, ha, hi, rfl⟩
  refine ⟨fun hi => (Startup.stepAt_all hp d hi.2).site hi.1, ?_⟩
  intro t e u ins hat hi hc hf
  rcases (Startup.stepAt_all hp d hi.2).step ins hat hi.1 hc hf with
    (hlt | ⟨d', t', hn, hl, ha, hi'⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by
      change ((Startup.siteMachine L g).next d e).map _ = _
      rw [hlt]
      rfl))
  · change Startup.succ L g d e = _ at hn
    by_cases hx : Startup.exitOf d' = none
    · exact .inl (.inr ⟨d', t', by simp [startupPrefix, hn, Option.filter, hx], hl, ha, hi', hx⟩)
    · exact .inl (.inl (by simp [startupPrefix, hn, Option.filter, hx]))
  · change Startup.succ L g d e = _ at hn
    exact .inr ⟨by simp [startupPrefix, hn], hd⟩

private theorem startupPrefix_step {e : Event} {a d : Startup.D} {n n' : Cls → Nat}
    (h : (thread P L g).next (.inl a, n) e = some (some (.inl d, n'))) :
    (startupPrefix L g).next a e = some (some d) := by
  obtain ⟨b, hb, hq⟩ := role_next_start (R := threadParts P L g) h
  rw [threadEnter_eq] at hq
  change Sum.inl d = enterTable (startupCode P L g) (threadPartTable P L g)
    (selectRole (startupEnter P L g) (sel P L g)) b at hq
  unfold enterTable V5.SiteMachine.enter at hq
  cases he : selectRole (startupEnter P L g) (sel P L g) b with
  | none =>
    simp only [he, Sum.inl.injEq] at hq
    subst b
    have hx : Startup.exitOf d = none := by
      simpa [startupEnter] using (selectRole_none.mp he)
    change Startup.succ L g a e = _ at hb
    simp [startupPrefix, hb, Option.filter, hx]
  | some i => simp [he] at hq

theorem startupPrefix_after (es : List Event) {d : Startup.D} {n : Cls → Nat}
    (h : (threadSite P L g).toMachine.after (some (threadSite P L g).init) es =
      some (some (.inl d, n))) :
    (startupPrefix L g).toMachine.after (some (startupPrefix L g).init) es = some (some d) := by
  induction es using List.reverseRecOn generalizing d n with
  | nil =>
    cases h
    rfl
  | @append_singleton es e ih =>
    change (threadSite P L g).toMachine.after (threadSite P L g).toMachine.init (es ++ [e]) = _ at h
    change (startupPrefix L g).toMachine.after (startupPrefix L g).toMachine.init (es ++ [e]) = _
    rw [V5.Core.Machine.after_snoc] at h
    rw [V5.Core.Machine.after_snoc]
    rcases hs : (threadSite P L g).toMachine.after (threadSite P L g).toMachine.init es with
      _ | _ | ⟨a | ⟨i, a⟩, nn⟩
    · rw [hs] at h
      cases h
    · rw [hs] at h
      cases h
    · rw [hs] at h
      have hp := ih hs
      change (startupPrefix L g).toMachine.after (startupPrefix L g).toMachine.init es = _ at hp
      rw [hp]
      change (threadSite P L g).next (.inl a, nn) e = _ at h
      rw [threadSite_next] at h
      exact startupPrefix_step h
    · rw [hs] at h
      change (threadSite P L g).next (.inr ⟨i, a⟩, nn) e = _ at h
      rw [threadSite_next] at h
      obtain ⟨a', -, ha⟩ := role_next_role (R := threadParts P L g) h
      cases ha

/-- Recover the firing at a followed startup site, including a possible fault event. -/
theorem startup_fired_prefix (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X)
    {k : Nat} {d : Startup.D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inl d, n))) :
    ∃ t ins o, (startupPrefix L g).AtD d t ∧ (startupPrefix L g).inv d ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  have hs : V5.Frame.stateAt (startupPrefix L) X g k = some (some d) :=
    startupPrefix_after _ hσ
  exact V5.Frame.fired_site (C := startupPrefix L)
    (fun _ _ => startupPrefix_sound hp) hX he hs (.inl rfl)

/-- A startup state that is not an exit sits at pc 97 or below. -/
theorem startup_pc_le {d : Startup.D} (hx : startupEnter P L g d = none) : d.site.pc ≤ 97 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> simp [Startup.Site.pc]
  | elect j => fin_cases j <;> simp [Startup.Site.pc]
  | init n => fin_cases n <;> simp [Startup.Site.pc, Startup.initPc]
  | enter r => simp [startupEnter, Startup.exitOf] at hx
  | _ => simp [Startup.Site.pc]

/-- **An event at a startup state is its site's event**: it has the startup's shape at the site's
pc, and the state is no exit. -/
theorem startup_ev (hp : Pre P L m) {X : Execution} (hX : Consistent L kernel Assumptions.all m X)
    {k : Nat} {d : Startup.D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inl d, n))) :
    Startup.Ev L g d e ∧ e.pc = d.site.pc ∧ startupEnter P L g d = none := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := startup_fired_prefix hp hX he hσ
  exact ⟨Startup.shape hp hat hi.1 hc hf, EventFrame.fires_source_pc hf,
    by simpa [startupEnter] using hi.2⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A lane's time at its trace's end

The glued time of a lane (`V5.Progress.threadTime (timed P L)`) is `0`, the time of its state
at the trace's end, or one past the time of its state before the last event when the machine
stops at that event (`time_last`). For the roles' time exports: a property of every such time
follows from the three cases, and the third one only at states where the machine can stop
(`tma_arr_next`: never at the TMA lane's arrivals). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {X : Execution} {g : Nat}

/-- **The three cases of a lane's time.** -/
theorem time_last {Q : Nat → Prop} (h0 : Q 0)
    (h1 : ∀ σ, threadStateAt P L X g (X.tr g).length = some (some σ) →
      Q (time P L g σ))
    (h2 : ∀ σ f, threadStateAt P L X g ((X.tr g).length - 1) = some (some σ) →
      (X.tr g)[(X.tr g).length - 1]? = some f → (thread P L g).toMachine.next (some σ) f = none →
      Q (time P L g σ + 1)) :
    Q (V5.Progress.threadTime (timed P L) X g) := by
  rw [threadTime_eq_stateAt]
  cases hs : threadStateAt P L X g (X.tr g).length with
  | some o =>
    cases o with
    | none => exact h0
    | some σ => exact h1 σ hs
  | none =>
    simp only
    cases hs' : threadStateAt P L X g ((X.tr g).length - 1) with
    | none => exact h0
    | some o =>
      cases o with
      | none => exact h0
      | some σ =>
        have hpos : 0 < (X.tr g).length := by
          rcases Nat.eq_zero_or_pos (X.tr g).length with h | h
          · rw [h, threadState_zero] at hs
            cases hs
          · exact h
        obtain ⟨f, hf⟩ : ∃ f, (X.tr g)[(X.tr g).length - 1]? = some f :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hn := threadState_succ (P := P) (L := L) hf
        rw [Nat.sub_add_cancel hpos, hs, hs'] at hn
        exact h2 σ f hs' hf hn.symm

/-- **The TMA lane's machine moves on at its arrivals.** -/
theorem tma_arr_next {d : Tma.D} {n : Cls → Nat} {f : Event}
    (hs : d.site = .rawArrive ∨ d.site = .coordFree) :
    (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) f ≠ none := by
  rcases hs with hs | hs <;>
    simp [V5.SiteMachine.toMachine, wg1Parts, subSites, Tma.succ, hs]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A TMA gather is of a use below the CTA's uses of its slot

A tensor load of the TMA lane to `rawReady b` follows `16 u + q` earlier loads to it, `q < 16`, of
a block `r < R` (the CTA's block count `blocksOf`, `Tma.LoopOk`, the lane's words `tma_words`), the
use `u` of the slot, so fewer than `16` times the CTA's uses of the slot. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The loads before a TMA gather are fewer than the sixteen loads of every use of its slot.** -/
theorem tma_gather_lt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k a : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : TmaAt L g e.pc) {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) {b : Fin 2}
    (hm : s.mbar = mbarLoc L (g / L.block) (.rawReady b)) :
    ((X.tr g).take k).countP (issuesTo (mbarLoc L (g / L.block) (.rawReady b))) <
      16 * ringUses 2 b.val (blocksOf P L (g / L.block)) := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨-, hr⟩ := hat
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, -, hE, hl, hw⟩ := tma_state hJ hi hev hpc hr
  obtain ⟨kk, hs⟩ := Tma.ev_gather hl hE hk
  have hpcR : 2165 < e.pc := by
    rw [hE.1, hs]
    exact (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc) kk
  obtain ⟨j, hjk, inst, hj⟩ := tma_won hp hX hFw he hub ⟨hpcR, hr.2⟩
  have hu : ((X.tr g).take k).countP (cls .ub) = 0 :=
    (state_count hσ .ub).symm.trans (state_ub hX hσ he)
  obtain ⟨d', n', heq, -, hwd, hRc⟩ := tma_win_state hp hX hFw hj hjk hσ hu
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq
  obtain ⟨⟨-, -, -, hrR, -, hbuf, -, -, -, -⟩, hn⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hRc
  have hrounds := tma_rounds_of (g := g) (d := d) (by simp [hs]) (by simp [hs]) hwd
  obtain ⟨-, hK⟩ := hE
  simp only [Tma.EvK, hs] at hK
  obtain ⟨a', s', hK, hmb⟩ | ⟨f, hK⟩ := hK
  · rw [hk] at hK
    simp only [Kind.tensorIssue.injEq] at hK
    obtain ⟨-, rfl⟩ := hK
    have hl' : MbarRow.loc L g (.rawReady b) =
        MbarRow.loc L g (.rawReady (slot2 d.cnt.toNat)) :=
      hm.symm.trans (hmb.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 d.cnt.toNat))))
    have hb : b = slot2 d.cnt.toNat := by
      have := Tma.loc_eq_iff.mp hl'
      cases this
      rfl
    have hI := lane5_issues hp hX hFw hw k (mbarLoc L (g / L.block) (.rawReady b))
    rw [hI, hn _ (by simp), Tma.tcnt_gather hp, hb]
    rw [hrounds] at hrR
    have hg := kk.isLt
    simp only [Tma.ind, Tma.Site.gN, hs, MbarRow.slot2, ringUses, ite_true, one_mul] at hrR ⊢
    omega
  · rw [hk] at hK
    cases hK

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 2's polls and arrivals are its role's

The warpgroup-2 instance of `Common/RoleLane.lean`: a lane of warps 8–11 synchronizes only at pcs
of warpgroup 2's code (`wg2_inRole`), so its prefix counts of successful polls and of arrivals on
an object are warpgroup 2's ledger's (`wg2_okPolls`, `wg2_arrivals`), before which no event is
undefined behaviour (`wg2_take_noUb`). For warpgroup 2's trace-level exports, which import this
file privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **A lane of warps 8–11 synchronizes only at pcs of warpgroup 2's code.** -/
theorem wg2_inRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) (hf : X.get (g, j) = some f)
    (hk : PollCommit f) : Dequant.inRole f = true := by
  obtain ⟨σ, h, hev, h0, h1, h2, hid⟩ := lane_role hp hX hFw hf hk
  cases h with
  | dequant d n _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Dequant.inRole, decide_eq_true_eq]
      omega
    · obtain ⟨-, hk'⟩ : Dequant.Ev L g d f := hev
      unfold Dequant.EvK at hk'
      rw [hx] at hk'
      exact (exit_not_sync hk' hk).elim
  | idle s n => exact absurd rfl (hid s n)
  | _ => exfalso; omega

/-- **A lane of warps 8–11's successful polls on `l` are warpgroup 2's ledger's.** -/
theorem wg2_okPolls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) (k : Nat) (l : Loc) :
    okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Dequant.cls (.acq l)) :=
  count_role (fun _ _ hj hk => wg2_inRole hp hX hFw hw hj hk) (fun _ => okPoll_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc =>
        cases ok <;> simp [Dequant.cls, Dequant.kindOf, sourceWaitSuccess, eq_comm]
      | _ => simp [Dequant.cls, Dequant.kindOf, sourceWaitSuccess]) k

/-- **A lane of warps 8–11's arrivals on `l` are warpgroup 2's ledger's.** -/
theorem wg2_arrivals (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) (k : Nat) (l : Loc) :
    arrivals l ((X.tr g).take k) = ((X.tr g).take k).countP (Dequant.cls (.arrive l)) :=
  count_role (fun _ _ hj hk => wg2_inRole hp hX hFw hw hj hk) (fun _ => arrives_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf, sourceArrive]
      | _ => simp [Dequant.cls, Dequant.kindOf, sourceArrive, eq_comm]) k

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last). -/
theorem wg2_take_noUb {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP (Dequant.cls .ub) = 0 :=
  take_noUb_of (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf] at h
    | _ => simp [Dequant.cls, Dequant.kindOf] at h) hX he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's polls and commits are its role's

The MMA instance of `Common/RoleLane.lean`: a lane of warp 4 synchronizes only at pcs of the MMA
code (`lane4_inRole`), so its prefix counts of successful polls and of commits on an object are
the MMA ledger's (`lane4_okPolls`, `lane4_commits`), before which no event is undefined behaviour
(`take_noUb`). For the MMA role's trace-level exports, which import this file privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **A lane of warp 4 polls successfully, commits, issues tensor copies and arrives only at pcs
of the MMA code.** -/
theorem lane4_inRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 4) (hf : X.get (g, j) = some f) (hk : PollCommit f) :
    Mma.inRole f = true := by
  obtain ⟨σ, h, hev, h0, h1, h2, hid⟩ := lane_role hp hX hFw hf hk
  cases h with
  | mma d n _ _ _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Mma.inRole, decide_eq_true_eq]
      omega
    · obtain ⟨-, hk'⟩ : Mma.Ev L g d f := hev
      unfold Mma.EvK at hk'
      rw [hx] at hk'
      exact (exit_not_sync hk' hk).elim
  | idle s n => exact absurd rfl (hid s n)
  | _ => exfalso; omega

/-- **A lane of warp 4's successful polls on `l` are the MMA ledger's.** -/
theorem lane4_okPolls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 4) (k : Nat) (l : Loc) :
    okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Mma.cls (.acq l)) :=
  count_role (fun _ _ hj hk => lane4_inRole hp hX hFw hw hj hk) (fun _ => okPoll_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf, sourceWaitSuccess, eq_comm]
      | tc t => cases t <;> simp [Mma.cls, Mma.kindOf, sourceWaitSuccess]
      | _ => simp [Mma.cls, Mma.kindOf, sourceWaitSuccess]) k

/-- **A lane of warp 4's commits addressing `l` are the MMA ledger's.** -/
theorem lane4_commits (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 4) (k : Nat) (l : Loc) :
    ((X.tr g).take k).countP (MbarRow.commitsTo l) =
      ((X.tr g).take k).countP (Mma.cls (.commit l)) :=
  count_role (fun _ _ hj hk => lane4_inRole hp hX hFw hw hj hk) (fun _ => commits_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf, MbarRow.commitsTo]
      | tc t => cases t <;> simp [Mma.cls, Mma.kindOf, MbarRow.commitsTo]
      | _ => simp [Mma.cls, Mma.kindOf, MbarRow.commitsTo]) k

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last). -/
theorem take_noUb {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP (Mma.cls .ub) = 0 :=
  take_noUb_of (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at h
    | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at h
    | _ => simp [Mma.cls, Mma.kindOf] at h) hX he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The elections of warpgroup 0 between its sites

The output chunks' elections are the warps 0 and 1's last four collectives, at the pcs
`1350, 1507, 1664, 1822` (`oel c`). A site's `seg` is the number of them before its pc
(`segOf_site`). A step of the machine adds one exactly at an election (`succ_seg`, for the warps
0 and 1, whose word `w` is at most `1`; a CTA is inside the batch); an election is reached only
from the same chunk's barrier, by the warps 0 and 1 (`succ_oel`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The number of the output chunks' elections before a pc. -/
@[expose]
def segOf (pc : Nat) : Nat := (([1350, 1507, 1664, 1822] : List Nat).filter (· < pc)).length

/-- A site is an election site. -/
@[expose]
def Site.isOel : Site → Bool
  | .oel _ => true
  | _ => false

/-- The chunk a site is in: the elections before it. -/
@[expose]
def Site.seg : Site → Nat
  | .old c | .oldw c | .ost2 c _ | .ofpx c | .obar c | .oel c => c.val
  | .otma c => c.val + 1
  | .commit | .ebar | .dealloc | .exit => 4
  | _ => 0

theorem segOf_site (s : Site) : segOf s.pc = s.seg := by
  cases s with
  | sld arm k => cases arm <;> fin_cases k <;> simp [segOf, Site.pc, Site.seg]
  | ost2 c k => fin_cases c <;> fin_cases k <;> simp [segOf, Site.pc, Site.seg, ost2Base]
  | pst k | pld k | ost k => fin_cases k <;> simp [segOf, Site.pc, Site.seg]
  | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c | otma c =>
    fin_cases c <;> simp [segOf, Site.pc, Site.seg]
  | _ => simp [segOf, Site.pc, Site.seg]

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem dataRd_eq {e : Event} {d d' : D} (h : dataRd e d = some (some d')) : d' = d := by
  unfold dataRd at h
  split at h <;> simp_all

theorem poll_eq {e : Event} {d d' : D} {s : Site} (h : poll e d s = some (some d')) :
    d' = d ∨ d' = { d with site := s } := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [poll, reduceCtorEq, Option.some.injEq] at h
  split_ifs at h
  · exact .inr h.symm
  · exact .inl h.symm

theorem tcLoad_eq {e : Event} {d d' : D} {s : Site} (h : tcLoad e d s = some (some d')) :
    d' = { d with site := s } := by
  unfold tcLoad at h
  split at h <;> simp_all

theorem ncWord_eq {e : Event} {f : BitVec 64 → D} {d' : D} (h : ncWord e f = some (some d')) :
    ∃ x, d' = f x := by
  unfold ncWord at h
  split at h
  · split at h
    · rename_i x _
      simp only [Option.some.injEq] at h
      exact ⟨x, h.symm⟩
    · cases h
    · cases h
  · cases h

theorem nextChunk_seg (k : Fin 4) (d : D) : (nextChunk k d).site.seg = k.val + 1 := by
  fin_cases k <;> rfl

theorem getD_seg (l : List Site) (d : Site) (k a : Nat) (hl : ∀ s ∈ l, s.seg = a)
    (hd : d.seg = a) : (l.getD k d).seg = a := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hd
  | some s => simpa using hl s (List.mem_of_getElem? hk)

theorem succ_seg {d d' : D} {e : Event} (hw : scmpi .gt .s w 1 = false)
    (hb : scmp .ge .s (r2W L g) (pw P.b) = false) (h : succ P L g w d e = some (some d')) :
    d'.site.seg = d.site.seg + if d.site.isOel then 1 else 0 := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [succ] at h
  all_goals try (obtain rfl := dataRd_eq h)
  all_goals try (obtain rfl | rfl := poll_eq h)
  all_goals try (obtain rfl := tcLoad_eq h)
  all_goals try (obtain ⟨x, rfl⟩ := ncWord_eq h)
  all_goals try (simp only [Option.some.injEq] at h; subst h)
  all_goals simp only [afterSmr, afterSink, afterA, loopEntry, finish, afterObar,
    afterEld, elemNext, afterOst, hw, hb, Bool.false_eq_true, ite_false]
  all_goals simp only [Site.isOel, Bool.false_eq_true, ite_false, Nat.add_zero, ite_true]
  all_goals try (simp [Site.seg]; done)
  all_goals try (rw [getD_seg _ _ _ 0 (by simp [Site.seg]) (by simp [Site.seg])]
                 simp [Site.seg])
  all_goals try (split_ifs <;> simp [Site.seg]; done)
  all_goals try (split_ifs <;> first
    | (dsimp only; rw [getD_seg _ _ _ 0 (by simp [Site.seg]) (by simp [Site.seg])];
       simp [Site.seg]; done)
    | (simp [Site.seg]; done))
  case sld =>
    rename_i arm k
    revert h
    fin_cases k <;> intro h <;> simp only at h <;> (obtain rfl := tcLoad_eq h) <;>
      simp [Site.seg]
  case pld =>
    rename_i k
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
      | (rw [getD_seg _ _ _ 0 (by simp [Site.seg]) (by simp [Site.seg])]; simp [Site.seg])
      | simp [Site.seg]
  case vote =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    simp [Site.seg]
  case arrS =>
    simp only [advance] at h ⊢
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [Site.seg]
  case ost2 =>
    rename_i c k
    split_ifs
    · simp [Site.seg]
    · dsimp only
      rw [getD_seg _ _ _ c.val (by simp [Site.seg]) (by simp [Site.seg])]
      simp [Site.seg]
  case oel =>
    rename_i c
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
      | (rw [nextChunk_seg]; simp [Site.seg])
      | simp [Site.seg]
  case otma =>
    rw [nextChunk_seg]
    simp [Site.seg]
  case exit => cases h

/-- A site is an output chunk's barrier. -/
@[expose]
def Site.isObar : Site → Bool
  | .obar _ => true
  | _ => false

theorem getD_notOel (l : List Site) (d : Site) (k : Nat) (hl : ∀ s ∈ l, s.isOel = false)
    (hd : d.isOel = false) : (l.getD k d).isOel = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hd
  | some s => simpa using hl s (List.mem_of_getElem? hk)

theorem nextChunk_notOel (c : Fin 4) (d : D) : (nextChunk c d).site.isOel = false := by
  fin_cases c <;> rfl

/-- **Only the barrier of a chunk leads to its election**, in the warps 0 and 1. -/
theorem succ_oel {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (h : succ P L g w d e = some (some d')) (ho : d'.site.isOel = true) :
    d.site.isObar = true ∧ scmpi .gt .s w 1 = false := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [succ] at h
  all_goals try (obtain rfl := dataRd_eq h)
  all_goals try (obtain rfl | rfl := poll_eq h)
  all_goals try (obtain rfl := tcLoad_eq h)
  all_goals try (obtain ⟨x, rfl⟩ := ncWord_eq h)
  all_goals try (simp only [Option.some.injEq] at h; subst h)
  all_goals simp only [afterSmr, afterSink, afterA, loopEntry, finish, afterObar, nextChunk,
    afterEld, elemNext, afterOst, hb, Bool.false_eq_true, ite_false] at ho ⊢
  all_goals try (simp [Site.isOel, Site.isObar] at ho ⊢; done)
  all_goals try (split_ifs at ho <;> simp [Site.isOel, Site.isObar] at ho ⊢; done)
  all_goals try (split_ifs at ho <;> first
    | (dsimp only at ho
       rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho
       cases ho)
    | (simp [Site.isOel] at ho; done))
  case sld =>
    rename_i arm k
    revert h
    fin_cases k <;> intro h <;> simp only at h <;> (obtain rfl := tcLoad_eq h) <;>
      simp [Site.isOel] at ho
  case pst =>
    rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho
    cases ho
  case pld =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> (try dsimp only at ho) <;>
      first
      | (rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho; cases ho)
      | simp [Site.isOel] at ho
  case vote =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    simp [Site.isOel] at ho
  case rstw =>
    rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho
    cases ho
  case arrS =>
    simp only [advance] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [Site.isOel] at ho
  case obar =>
    rename_i c
    split_ifs at ho with hh
    · dsimp only at ho
      rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho
      cases ho
    · exact ⟨rfl, by simpa using hh⟩
  case oel =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
      | (rw [nextChunk_notOel] at ho; cases ho)
      | simp [Site.isOel] at ho
  case otma =>
    rw [getD_notOel _ _ _ (by simp [Site.isOel]) (by simp [Site.isOel])] at ho
    cases ho
  case exit => cases h

/-- The barrier of a chunk leads to its election, in the warps 0 and 1. -/
theorem succ_obar {d d' : D} {e : Event} {c : Fin 4} (hw : scmpi .gt .s w 1 = false)
    (hs : d.site = .obar c) (h : succ P L g w d e = some (some d')) : d'.site = .oel c := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hs
  subst hs
  simp only [succ, afterObar, hw, Bool.false_eq_true, ite_false, Option.some.injEq] at h
  subst h
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # The vote of warpgroup 0 is reached only from the row-maximum load

`succ_vote`: a step of the control machine lands on the vote site only from the load of the row
maxima (`mld`). Its event is a load, so a lane at the vote has not waited for a record. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem getD_notVote (l : List Site) (d : Site) (k : Nat) (hl : ∀ s ∈ l, s ≠ .vote)
    (hd : d ≠ .vote) : l.getD k d ≠ .vote := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hd
  | some s => simpa using hl s (List.mem_of_getElem? hk)

theorem nextChunk_notVote (c : Fin 4) (d : D) : (nextChunk c d).site ≠ .vote := by
  fin_cases c <;> simp [nextChunk]

/-- **Only the load of the row maxima leads to the vote.** -/
theorem succ_vote {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (h : succ P L g w d e = some (some d')) (ho : d'.site = .vote) : d.site = .mld := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [succ] at h
  all_goals try (obtain rfl := dataRd_eq h)
  all_goals try (obtain rfl | rfl := poll_eq h)
  all_goals try (obtain rfl := tcLoad_eq h)
  all_goals try (obtain ⟨x, rfl⟩ := ncWord_eq h)
  all_goals try (simp only [Option.some.injEq] at h; subst h)
  all_goals simp only [afterSmr, afterSink, afterA, loopEntry, finish, afterObar, nextChunk,
    afterEld, elemNext, afterOst, hb, Bool.false_eq_true, ite_false] at ho ⊢
  all_goals try (simp at ho ⊢; done)
  all_goals try (split_ifs at ho <;> simp at ho; done)
  all_goals try (split_ifs at ho <;> dsimp only at ho <;>
      exact absurd ho (getD_notVote _ _ _ (by simp) (by simp)))
  case sld =>
    rename_i arm k
    revert h
    fin_cases k <;> intro h <;> simp only at h <;> (obtain rfl := tcLoad_eq h) <;>
      simp at ho
  case pst =>
    exact absurd ho (getD_notVote _ _ _ (by simp) (by simp))
  case pld =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> (try dsimp only at ho) <;>
      first
      | exact absurd ho (getD_notVote _ _ _ (by simp) (by simp))
      | simp at ho
  case vote =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    simp at ho
  case rstw =>
    exact absurd ho (getD_notVote _ _ _ (by simp) (by simp))
  case arrS =>
    simp only [advance] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp at ho
  case oel =>
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
      | exact absurd ho (nextChunk_notVote _ _)
      | simp at ho
  case otma =>
    exact absurd ho (getD_notVote _ _ _ (by simp) (by simp))
  case exit => cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # The value thread machine `threadD`

Every role of `thread` (`Common/Roles.lean`) is a UB-tolerant control machine: the data
registers are havocked, so `Follow` never reads a value. `threadD` is the same glue with a value
(data) machine in the slot of each role whose values the results read, beside the control one:
warpgroup 2 (`dequantDCode`: the raw and scale words it read and the chunks it stored) and
warpgroup 0 (`wg0DCode`: the softmax statistics and the output). The other roles keep their
control machine (their data is trivial). A slot's data machine erases to its control machine
(`V5.SiteMachine.Erases`): same first state, and every step it follows is the
control machine's step on the erased states.

**The slots.** A value lane replaces its slot's body by its role's data machine
(`<Role>.Data.code`) and the slot's erasure by the machine's projection, and proves in
`Common/DataSound.lean` its steps (`<role>D_steps`) and its first state from the control
machine's (`<role>D_start`). Until then the slot is the control machine (`id` erasure).

`thread` and every statement above it are untouched: `threadD` is a second machine of the same
threads, and `control_of_data` brings a followed value state down to the control state on the
same prefix of the trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- **Slot `Dequant` (values)**: warpgroup 2's data machine. -/
@[expose, reducible] def dequantDCode (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Dequant.Data.sites P L g w) (Dequant.Data.stateFacts P L g)

/-- **Slot `Dequant` (values)**: the erasure to the control state. -/
@[expose]
def dequantErase (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    (dequantDCode P L g w).D → (dequantCode P L g w).D := Dequant.Data.D.c

/-- **Slot `Wg0` (values)**: warpgroup 0's data machine. -/
@[expose, reducible] def wg0DCode (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Wg0.Data.sites P L g w) (Wg0.Data.stateFacts P L g w)

/-- **Slot `Wg0` (values)**: the erasure to the control state. -/
@[expose]
def wg0Erase (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    (wg0DCode P L g w).D → (wg0Code P L g w).D := Wg0.Data.D.c

/-- The selected warpgroup's value site machine. -/
@[expose, reducible]
def valueRole (P : Params) (L : Launch) (g : Nat) :
    Entry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .wg0 => Wg0.Data.sites P L g (warpW L g)
  | .wg1 => wg1Loop P L g
  | .dequant => Dequant.Data.sites P L g (warpW L g)

@[expose, reducible]
def valueRoleFacts (P : Params) (L : Launch) (g : Nat) :
    (i : Entry) → (valueRole P L g i).D → List (Nat × Value)
  | .wg0 => (wg0DCode P L g (warpW L g)).facts
  | .wg1 => (wg1Code P L g).facts
  | .dequant => (dequantDCode P L g (warpW L g)).facts

/-- The register-table view of the value role. -/
@[expose, reducible]
def fragD (P : Params) (L : Launch) (g : Nat) (i : Entry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (valueRole P L g i) (valueRoleFacts P L g i)

/-- The erasure of a value fragment's state. -/
@[expose]
def eraseFrag (P : Params) (L : Launch) (g : Nat) : ∀ r, (fragD P L g r).D → (frag P L g r).D
  | .wg0 => wg0Erase P L g (warpW L g)
  | .wg1 => id
  | .dequant => dequantErase P L g (warpW L g)


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The value thread machine is sound (UB-tolerant)

The value thread follows every launched thread from the same startup and hand-offs as the
control thread. Each value slot extends the control steps and the first state with its facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Warpgroup two's value steps refine its native control steps. -/
theorem dequantD_steps (hp : Pre P L m) (d : Dequant.Data.D) :
    (Dequant.Data.sites P L g (warpW L g)).StepAt d :=
  (Dequant.Data.siteOver P L g _).stepAt (Dequant.Control.siteSteps (w := warpW L g) hp)
    (Dequant.Data.dataStep_all (P := P) (L := L) (g := g) (w := warpW L g) d)

/-- **Slot `Dequant` (values)**: its first state from the control machine's. -/
theorem dequantD_start {w : BitVec 64} {t : TState}
    (h : (dequantCode P L g w).AtD (dequantCode P L g w).init t) :
    (dequantDCode P L g w).AtD (dequantDCode P L g w).init t ∧
      (dequantDCode P L g w).inv (dequantDCode P L g w).init := by
  obtain ⟨hpc, hsub, hacc, hf, hF⟩ := h
  refine ⟨⟨hpc, hsub, hacc, hf, ?_⟩, Nat.one_pos⟩
  change Holds t.regs (_ ++ Dequant.Data.dF _ _ _)
  rw [holds_append]
  exact ⟨hF, trivial⟩

/-- Warpgroup zero's value steps refine its native control steps. -/
theorem wg0D_steps (hp : Pre P L m) (d : Wg0.Data.D) :
    (Wg0.Data.sites P L g (warpW L g)).StepAt d :=
  (Wg0.Data.siteOver P L g _).stepAt (Wg0.Control.siteSteps hp) (Wg0.Data.dataStep_all hp d)

/-- **Slot `Wg0` (values)**: its first state from the control machine's. -/
theorem wg0D_start {t : TState}
    (h : (wg0Code P L g (warpW L g)).AtD (wg0Code P L g (warpW L g)).init t ∧
      (wg0Code P L g (warpW L g)).inv (wg0Code P L g (warpW L g)).init) :
    (wg0DCode P L g (warpW L g)).AtD (wg0DCode P L g (warpW L g)).init t ∧
      (wg0DCode P L g (warpW L g)).inv (wg0DCode P L g (warpW L g)).init := by
  obtain ⟨⟨hpc, hsub, hacc, hf, hF⟩, hi⟩ := h
  refine ⟨⟨hpc, hsub, hacc, hf, ?_⟩, hi⟩
  change Holds t.regs (_ ++ Wg0.Data.dF _ _)
  rw [holds_append]
  exact ⟨hF, trivial⟩

/-- The value roles share warpgroup one's control loop and the entry stubs. -/
@[expose, reducible]
def valueParts (P : Params) (L : Launch) (g : Nat) :
    Entry ⊕ Entry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .inl i => valueRole P L g i
  | .inr r => stubSite L g (Entry.pc r) True

@[expose, reducible]
def valuePartFacts (P : Params) (L : Launch) (g : Nat) :
    (i : Entry ⊕ Entry) → (valueParts P L g i).D → List (Nat × Value)
  | .inl i => valueRoleFacts P L g i
  | .inr _ => fun _ => []

@[expose, reducible]
def valuePartTable (P : Params) (L : Launch) (g : Nat) (i : Entry ⊕ Entry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (valueParts P L g i) (valuePartFacts P L g i)

/-- Dispatch each thread to its V5 value role at the startup handoff. -/
@[expose, reducible]
def valueDispatch (P : Params) (L : Launch) (g : Nat) :=
  (Startup.siteMachine L g).toDeferred.branch (valueParts P L g)
    (selectRole (startupEnter P L g) (sel P L g))

/-- The V5 value thread with the control thread's event ledger. -/
@[expose, reducible]
def valueThreadSite (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  (valueDispatch P L g).counted cls
/-- The strict view of the value thread uses its native dispatcher. -/
@[expose, reducible] def threadD (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .inline kernel Assumptions.all L g :=
  (valueThreadSite P L g).toInline

/-- Erase value facts from a role state, preserving entry stub states. -/
@[expose]
def eraseValuePart (P : Params) (L : Launch) (g : Nat) :
    ∀ j, (valueParts P L g j).D → (threadParts P L g j).D
  | .inl i => eraseFrag P L g i
  | .inr _ => id

/-- The erasure of the counted value thread state. -/
@[expose]
def eraseThread (P : Params) (L : Launch) (g : Nat) (s : (valueThreadSite P L g).D) :
    (threadSite P L g).D :=
  (V5.SiteMachine.eraseSum (eraseValuePart P L g) s.1, s.2)

section

theorem valueEnter_eq (d : Startup.D) :
    V5.SiteMachine.enter (Startup.siteMachine L g).toDeferred (valueParts P L g)
        (selectRole (startupEnter P L g) (sel P L g)) d =
      enterTable (startupCode P L g) (valuePartTable P L g)
        (selectRole (startupEnter P L g) (sel P L g)) d := rfl

/-- The native value state after the first `k` events of the lane. -/
abbrev valueStateAt (P : Params) (L : Launch) (X : Execution) (g k : Nat) :
    Option (Option (threadD P L g).D) :=
  V5.Frame.stateAt (valueThreadSite P L) X g k

theorem valueState_zero {X : Execution} :
    valueStateAt P L X g 0 = some (some (threadD P L g).init) :=
  V5.Frame.stateAt_zero

/-- Express the native successor with the existing data role tables. -/
theorem valueState_succ {X : Execution} {k : Nat} {e : Event}
    (he : (X.tr g)[k]? = some e) :
    valueStateAt P L X g (k + 1) =
      (valueStateAt P L X g k).bind fun σ => (threadD P L g).toMachine.next σ e := by
  unfold valueStateAt
  rw [V5.Frame.stateAt_succ (C := valueThreadSite P L) he]
  congr 1
  funext σ
  cases σ with
  | none => rfl
  | some _ => rfl

/-- The native dispatcher transfers the startup's facts to the selected role. -/
theorem valueSite_handoff :
    V5.SiteMachine.Handoff (Startup.siteMachine L g).toDeferred (valueParts P L g)
      (selectRole (startupEnter P L g) (sel P L g)) := by
  intro d j t hx ha hi
  have h := threadSite_handoff d j t hx ha hi
  rcases j with i | r
  · cases i with
    | wg0 => exact wg0D_start h
    | wg1 => exact h
    | dequant => exact dequantD_start (w := warpW L g) h.1
  · exact h

theorem valueThread_sound (hp : Pre P L m) : (valueThreadSite P L g).Sound := by
  apply V5.SiteMachine.counted_sound
  refine V5.SiteMachine.branch_sound ?_ ?_ ?_ ?_
  · obtain ⟨t, ht, hgood⟩ := Startup.start (g := g) hp
    exact ⟨t, ht, .inl hgood⟩
  · intro d hx
    exact (Startup.stepAt_all (g := g) hp d (by
      simpa [selectRole, startupEnter] using hx)).toDeferred
  · rintro (i | r) d
    · cases i with
      | wg0 => exact wg0D_steps hp d
      | dequant => exact dequantD_steps hp d
      | wg1 => exact wg1Loop_steps hp d
    · exact stubSite_step (fun _ => entry_sites r) d
  · exact valueSite_handoff

/-- A startup step is strict in the value thread. -/
theorem valueThread_start_stepFor (hp : Pre P L m) {d : Startup.D} {n : Cls → Nat}
    {e : Event} : (valueThreadSite P L g).StepFor (.inl d, n) e := by
  apply V5.SiteMachine.counted_stepFor (C := valueDispatch P L g)
  exact V5.SiteMachine.branch_inl_stepFor (startupSite_stepFor hp) valueSite_handoff

/-- A strict value step is strict in the counted dispatch. -/
theorem valueThread_role_stepFor {i : Entry ⊕ Entry} {d : (valueParts P L g i).D}
    {n : Cls → Nat} {e : Event} (h : (valueParts P L g i).StepFor d e) :
    (valueThreadSite P L g).StepFor (.inr ⟨i, d⟩, n) e := by
  apply V5.SiteMachine.counted_stepFor (C := valueDispatch P L g)
  exact V5.SiteMachine.branch_inr_stepFor h

/-- Recover the concrete firing in the V5 value thread after a strict predecessor step. -/
theorem valueThread_strict_site (hp : Pre P L m)
    {X : Execution} {k : Nat} (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} {σ : (threadD P L g).D} (he : X.get (g, k) = some e)
    (hσ : valueStateAt P L X g k = some (some σ))
    (hprev : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
      valueStateAt P L X g j = some (some dj) →
      (threadD P L g).next dj ej = some (some σ) → (valueThreadSite P L g).StepFor dj ej) :
    ∃ t o ins, (threadD P L g).Good (some σ) t ∧
      kernel.code[(threadD P L g).pc σ]? = some ins ∧
      Fires ((threadD P L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, o, ins, ha, hi, hc, hf⟩ :=
    V5.Frame.strict_site (C := valueThreadSite P L)
      (fun _ _ => valueThread_sound hp) hX he hσ
      (fun _ => by
        obtain ⟨t, ht, ha, hi⟩ := startup_start (g := g) hp
        exact ⟨t, ht, Startup.siteAt_iff_facts.mpr ha, ⟨hi, rfl⟩⟩)
      (fun j dj ej hj hej hs hn => hprev j dj ej hj hej
        hs hn)
  exact ⟨t, o, ins, ⟨ha, hi⟩, hc, hf⟩

private theorem valuePart_erases (i : Entry ⊕ Entry) :
    V5.SiteMachine.Erases (valueParts P L g i) (threadParts P L g i)
      (eraseValuePart P L g i) := by
  rcases i with i | r
  · cases i with
    | wg0 => exact (Wg0.Data.siteOver P L g _).erases rfl
    | wg1 => exact V5.SiteMachine.Erases.rfl' _
    | dequant => exact (Dequant.Data.siteOver P L g _).erases rfl
  · exact V5.SiteMachine.Erases.rfl' _

theorem valueThread_erases :
    V5.SiteMachine.Erases (valueThreadSite P L g) (threadSite P L g) (eraseThread P L g) := by
  have h := (V5.SiteMachine.Erases.branch
    (P := (Startup.siteMachine L g).toDeferred)
    (exit := selectRole (startupEnter P L g) (sel P L g)) (valuePart_erases (P := P))).counted cls
  convert h using 1
  funext d
  rcases d with ⟨d | d, n⟩ <;> rfl

/-- Recover the concrete firing at a followed site of the value thread. -/
theorem valueThread_fired_site {X : Execution} {k : Nat} {d : (threadD P L g).D} {e : Event}
    (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (hd : valueStateAt P L X g k = some (some d))
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ t ins o, (threadD P L g).AtD d t ∧ (threadD P L g).inv d ∧
      kernel.code[(threadD P L g).pc d]? = some ins ∧
      Fires ((threadD P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, ha, hi, hc, hf⟩ :=
    V5.Frame.fired_site (C := valueThreadSite P L)
      (fun _ _ => valueThread_sound hp) hX he hd
      (.inr fun pc f heq => hu f (congrArg Event.kind heq))
  exact ⟨t, ins, o, ha, hi, hc, hf⟩

/-- The event's source PC is that of its followed value site. -/
theorem valueThread_event_pc {X : Execution} {k : Nat} {d : (threadD P L g).D} {e : Event}
    (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (hd : valueStateAt P L X g k = some (some d))
    (hu : ∀ f, e.kind ≠ .ub f) : e.pc = (threadD P L g).pc d := by
  obtain ⟨_, _, _, _, _, _, hf⟩ := valueThread_fired_site hp hX he hd hu
  exact EventFrame.fires_source_pc hf

/-- A followed value state erases to the control state before the same event. -/
theorem control_of_data {X : Execution} {k : Nat} {s : (threadD P L g).D}
    (hs : valueStateAt P L X g k = some (some s)) :
    threadStateAt P L X g k = some (some (eraseThread P L g s)) :=
  V5.Frame.stateAt_erase (C' := valueThreadSite P L) (C := threadSite P L)
    (fun _ => valueThread_erases) hs

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives a state has made, from its pc

`ncT x σ`: the number of the lane's warp's collectives before the state's pc (`ncW`). It is the
number of warp collectives in the thread's prefix (`ncT_count`) when every step keeps it
(`ncT_step`: it grows by one exactly at a state at a collective). The role files prove the step
at their states; the facts of a lane that do not depend on its role are here: a state is at a
collective exactly when its pc is one of `collPcs` (`collAt_iff`), a collective event comes from
such a state, and an exit event is at the final `ret` (`exit_nc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **The collectives a state has made**: its warp's list entries below its pc. -/
@[expose]
def ncT (P : Params) (L : Launch) (x : Nat) (σ : (thread P L x).D) : Nat :=
  ncW (warpOf L x) ((thread P L x).pc σ)

/-- A state is at a warp collective exactly when its pc is one of `collPcs`. -/
theorem collAt_iff {σ : (thread P L x).D} :
    CollAt P L x σ ↔ (thread P L x).pc σ ∈ collPcs :=
  ⟨fun ⟨_, h, hc⟩ => collIns_pc h hc, fun h => collPcs_ins h⟩

theorem ncW_six (w : Nat) : ncW w 6 = 0 := by
  unfold ncW collList
  repeat' split
  all_goals decide

/-- No collective before the first state. -/
theorem ncT_init : ncT P L x (thread P L x).init = 0 := ncW_six _

/-- **The prefix count of warp collectives is `ncT`**, when every step on an event that is no
undefined behaviour keeps it. -/
theorem ncT_count (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X)
    (hstep : ∀ {k σ e σ'}, X.get (x, k) = some e →
      threadStateAt P L X x k = some (some σ) →
      (thread P L x).next σ e = some (some σ') →
      ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0) :
    ∀ k σ, threadStateAt P L X x k = some (some σ) →
      ((X.tr x).take k).countP V5.Progress.isWarpColl = ncT P L x σ := by
  refine thread_count V5.Progress.isWarpColl (ncT P L x) ncT_init ?_
  intro k e σ σ' he hσ _ hn
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [show X.get (x, k) = some e from he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  have hpc := thread_event_pc hp hX he hσ hne
  have hc := coll_iff_pc hX (show X.get (x, k) = some e from he) hne
  rw [hstep he hσ hn]
  by_cases hcA : (thread P L x).pc σ ∈ collPcs
  · have : V5.Progress.isWarpColl e = true := hc.mpr (hpc ▸ hcA)
    simp [hcA, this]
  · have : V5.Progress.isWarpColl e ≠ true := fun h => hcA (hpc ▸ hc.mp h)
    simp [hcA, this]

/-- A collective event is fired from a state at a collective. -/
theorem coll_isP (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {σ : (thread P L x).D} {e : Event}
    (hσ : threadStateAt P L X x k = some (some σ)) (he : X.get (x, k) = some e)
    (hc : V5.Progress.isWarpColl e = true) : CollAt P L x σ := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => by
    obtain ⟨pc, kd⟩ := e; simp only at hf; subst hf; simp [V5.Progress.isWarpColl] at hc
  have hpc := thread_event_pc hp hX he hσ hne
  exact collAt_iff.mpr (hpc ▸ coll_event_pc hX he hc)

theorem collList_lt (w : Nat) : ∀ c ∈ collList w, c < 2557 := by
  intro c hc
  unfold collList at hc
  repeat' split at hc
  all_goals (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega)

/-- Past the last collective every list entry is counted. -/
theorem ncW_big {w pc : Nat} (h : 2557 ≤ pc) : ncW w pc = (collList w).length := by
  unfold ncW
  rw [List.filter_eq_self.mpr]
  intro c hc
  have := collList_lt w c hc
  simp only [decide_eq_true_eq]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The paired Tensor Memory operations at a trace event

The ledger class `Cls.tmem` counts a thread's paired Tensor Memory operations
(`Tmem.Pair.isTmemOp`); the startup's slot keeps `Startup.RefT`, warpgroup 0's `Wg0.TmemAt` at
that count. `startup_tmem` and `wg0_tmem` take them at a trace event, at the thread's prefix
count `Tmem.Pair.tmemOps`; `exit_tmem`: a lane of warp 0 exits after three operations (its exit
is warpgroup 0's, the one case split on the role). The roles' exports import this file
privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- The class `tmem` counts the paired operations. -/
theorem count_tmem {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) :
    σ.2 .tmem = Tmem.Pair.tmemOps ((X.tr g).take k) :=
  state_count hσ .tmem

/-- **A startup event at its count and warp words**: its state's `RefT` at the thread's prefix
count and its `RefW`. -/
theorem startup_tmemW (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d sh, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.RefW L g d sh ∧
      Startup.Ev L g d e ∧ Startup.exitOf d = none := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hW, hE, hx, -⟩ := startup_state hJ hi hev hpc' hpc
  obtain ⟨-, -, hT⟩ := hJ
  rw [show n .tmem = _ from count_tmem hσ] at hT
  exact ⟨d, _, hT, hW, hE, hx⟩

/-- **A startup event at its count**: its state's `RefT` at the thread's prefix count. -/
theorem startup_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none := by
  obtain ⟨d, -, hT, -, hE, hx⟩ := startup_tmemW hp hX hFw he hub hpc
  exact ⟨d, hT, hE, hx⟩

/-- **A warpgroup-0 event at its count**: its state's `TmemAt` at the thread's prefix count. -/
theorem wg0_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d : Wg0.Control.D, Wg0.TmemAt (warpW L g) d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧
      Wg0.Ev P L g (warpW L g) d e := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc hr
  obtain ⟨-, ⟨-, hT⟩, -, -⟩ := hJ
  have hT := hT (state_ub hX hσ he)
  rw [show n .tmem = _ from count_tmem hσ] at hT
  exact ⟨d, hT, hE⟩

/-- The warp word is `0` exactly in warp 0. -/
theorem warpW_zero (hp : Pre P L m) :
    scmpi .ne .b (warpW L g) 0 = false ↔ warp L g = 0 := by
  rw [Startup.warpW_ne hp]
  simp only [warpOf, tidOf_eq hp, warp, tidOf_x_eq hp, decide_eq_false_iff_not, not_not]

/-- **A lane of warp 0 exits after three paired operations**: its exit is warpgroup 0's return,
after the deallocation. -/
theorem exit_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (hw : warp L g = 0) : Tmem.Pair.tmemOps ((X.tr g).take k) = 3 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun f h => by cases h)
  have hR := state_role hJ hi
  have hw' : warpOf L g = 0 := by
    simp only [warp, tidOf_x_eq hp] at hw
    simp only [warpOf, tidOf_eq hp, hw]
  cases hR with
  | startup d n _ _ hx _ _ =>
    exfalso
    have hE : Startup.Ev L g d ⟨pc, .exit⟩ := hev
    obtain ⟨site, x1, x2⟩ := d
    cases site with
    | sh j => fin_cases j <;> simp [Startup.Ev] at hE
    | enter r => simp [Startup.exitOf] at hx
    | _ => simp [Startup.Ev] at hE
  | wg0 d n _ _ _ _ =>
    obtain ⟨-, ⟨-, hT⟩, -, -⟩ := hJ
    have hT := hT (state_ub hX hσ he)
    rw [show n .tmem = _ from count_tmem hσ] at hT
    have hs : (d : Wg0.Control.D).site = .exit := by
      obtain ⟨-, hE⟩ : Wg0.Ev P L g (warpW L g) d ⟨pc, .exit⟩ := hev
      obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
      cases s <;> simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
        Wg0.PollEv, Wg0.ArrEv] at hE ⊢
    have h0 : scmpi .ne .b (warpW L g) 0 = false := (warpW_zero hp).2 hw
    simp [Wg0.TmemAt, hs, h0] at hT
    exact hT
  | head _ _ _ _ _ _ h => omega
  | idle _ _ _ h _ _ => omega
  | index _ _ _ h _ _ => omega
  | mma _ _ _ _ _ h _ _ => omega
  | tma _ _ _ _ _ h _ _ => omega
  | dequant _ _ _ h _ _ => omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # An event at an index state

An event of a followed lane that is no undefined behaviour, at an index state, is the site's event
(`ix_evAt`), the lane passes the gate of the index warp and has made at least three shuffles. The
loads and shuffles of the index warp are at pcs of its code (`ix_pcRange`, `ix_shflPc`). -/

/-! # The index warp's strict window along a trace

`ix_windowAt`: `ix_window` (`Common/StrictIndex.lean`) for a lane's trace: from the state before the
head's shuffle (position `k0`) to the state before event `i`, when the events from `k0` up to `i`
are well formed (`IxWfT`), the state `σ` before `i` satisfies `IxOk` and is strictly good with the
tag invariant, and fires its event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The window along a lane's trace.** -/
theorem ix_windowAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hgate : subOk L g .index = true) {k0 i : Nat} {n0 : Cls → Nat}
    (hk0 : threadStateAt P L X g k0 = some (some (hshState P L g n0))) (hlt : k0 < i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) {e' : Event}
    (hn : (X.tr g)[i]? = some e')
    (hW : ∀ e ∈ ((X.tr g).drop k0).take (i - k0), IxWfT P e) :
    IxOk P L g σ ∧ ∃ t1 o', (thread P L g).Good (some σ) t1 ∧ QT ixQt t1 ∧
      EStep kernel Assumptions.all L g t1 e' o' := by
  obtain ⟨o0, hr⟩ := hX.thr g hg
  obtain ⟨m', hm'⟩ : ∃ m', i = k0 + (m' + 1) := ⟨i - k0 - 1, by omega⟩
  have hi : i - k0 = m' + 1 := by omega
  rw [hi] at hW
  have hafter2 : (threadSite P L g).toMachine.after (some (hshState P L g n0))
      (((X.tr g).drop k0).take (m' + 1)) = some (some σ) := by
    have h1 : (threadSite P L g).toMachine.after (some (threadSite P L g).init)
        ((X.tr g).take i) = some (some σ) := hσ
    have h2 : (X.tr g).take i = (X.tr g).take k0 ++ ((X.tr g).drop k0).take (m' + 1) := by
      rw [hm', ← List.take_add]
    rw [h2] at h1
    have ha := V5.Core.Machine.after_append (threadSite P L g).toMachine
      (some (threadSite P L g).init) ((X.tr g).take k0)
      (((X.tr g).drop k0).take (m' + 1))
    replace h1 := ha.symm.trans h1
    rw [show (threadSite P L g).toMachine.after (some (threadSite P L g).init) ((X.tr g).take k0) =
      some (some (hshState P L g n0)) from hk0] at h1
    exact h1
  rw [hm'] at hn
  exact ix_window hp hr (V5.SiteMachine.reach_init (threadSite_sound hp))
    hk0 hgate ⟨n0, rfl⟩ hW hafter2 hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The event at an index state is the site's**, the gate passes and three shuffles are made. -/
theorem ix_evAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {d : Index.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (idxState P L g d n))) :
    Index.Ev P L g d e ∧ subOk L g .index = true ∧ 3 ≤ n .shfl := by
  obtain ⟨σ, hσ', hJ, -, hev, -⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  obtain ⟨-, hR, -, -⟩ := hJ
  obtain ⟨h3, hgate, -⟩ : 3 ≤ n .shfl ∧ subOk L g .index = true ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) := hR
  exact ⟨hev, hgate, h3⟩

/-- A site whose event is no exit is at a pc of the index code. -/
theorem ix_pcRange {d : Index.D} {e : Event} (hev : Index.Ev P L g d e) (hne : e.kind ≠ .exit) :
    2332 ≤ e.pc ∧ e.pc < 2587 := by
  obtain ⟨h1, h2⟩ := hev
  rw [h1]
  obtain ⟨site, el, ac, c⟩ := d
  cases site <;> simp [IxSite.pc] at h2 ⊢
  all_goals exact absurd h2 hne

/-- **A shuffle of the index warp is at one of its four shuffle sites.** -/
theorem ix_shflSite {d : Index.D} {e : Event} (hev : Index.Ev P L g d e) {md : ShflMode}
    {a : Value} {b c : Nat} {r : Value} {ok : Bool} (hk : e.kind = .shfl md a b c r ok) :
    d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2 := by
  obtain ⟨-, h2⟩ := hev
  obtain ⟨site, el, ac, c⟩ := d
  cases site <;> simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
    Index.StoreEv, hk] at h2 ⊢

/-- The pcs of the four shuffle sites. -/
theorem ix_shflPc {d : Index.D} {e : Event} (hev : Index.Ev P L g d e)
    (hs : d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2) :
    e.pc = 2464 ∨ e.pc = 2467 ∨ e.pc = 2553 ∨ e.pc = 2556 := by
  rw [hev.1]
  rcases hs with h | h | h | h <;> rw [h] <;> simp [IxSite.pc]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's polls and arrivals are its role's

The warpgroup-0 instance of `Common/RoleLane.lean`: a lane of warps 0–3 synchronizes only at pcs
of warpgroup 0's code (`wg0_inRole`), so its prefix counts of successful polls and of arrivals on
an object are warpgroup 0's ledger's (`wg0_okPolls`, `wg0_arrivals`), before which no event is
undefined behaviour (`wg0_take_noUb`). For warpgroup 0's trace-level exports, which import this
file privately. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **A lane of warps 0–3 synchronizes only at pcs of warpgroup 0's code.** -/
theorem wg0_inRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hf : X.get (g, j) = some f)
    (hk : PollCommit f) : Wg0.inRole f = true := by
  obtain ⟨σ, h, hev, h0, h1, h2, hid⟩ := lane_role hp hX hFw hf hk
  cases h with
  | wg0 d n _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Wg0.inRole, decide_eq_true_eq]
      omega
    · obtain ⟨-, hk'⟩ : Wg0.Ev P L g (warpW L g) d f := hev
      unfold Wg0.EvK at hk'
      rw [hx] at hk'
      exact (exit_not_sync hk' hk).elim
  | idle s n => exact absurd rfl (hid s n)
  | _ => exfalso; omega

/-- **A lane of warps 0–3's successful polls on `l` are warpgroup 0's ledger's.** -/
theorem wg0_okPolls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (k : Nat) (l : Loc) :
    okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Wg0.cls (.acq l)) :=
  count_role (fun _ _ hj hk => wg0_inRole hp hX hFw hw hj hk) (fun _ => okPoll_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc =>
        cases ok <;> simp [Wg0.cls, Wg0.kindOf, sourceWaitSuccess, eq_comm]
      | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf, sourceWaitSuccess]
      | _ => simp [Wg0.cls, Wg0.kindOf, sourceWaitSuccess]) k

/-- **A lane of warps 0–3's arrivals on `l` are warpgroup 0's ledger's.** -/
theorem wg0_arrivals (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (k : Nat) (l : Loc) :
    arrivals l ((X.tr g).take k) = ((X.tr g).take k).countP (Wg0.cls (.arrive l)) :=
  count_role (fun _ _ hj hk => wg0_inRole hp hX hFw hw hj hk) (fun _ => arrives_sync)
    (fun f => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | wait l' q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf, sourceArrive]
      | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf, sourceArrive]
      | _ => simp [Wg0.cls, Wg0.kindOf, sourceArrive, eq_comm]) k

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last). -/
theorem wg0_take_noUb {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP (Wg0.cls .ub) = 0 :=
  take_noUb_of (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf] at h
    | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf] at h
    | _ => simp [Wg0.cls, Wg0.kindOf] at h) hX he

/-- **A barrier event of a lane of warps 0–3** is the startup's (below pc 103) or at a pc of
warpgroup 0's code. -/
theorem wg0_barRole (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hf : X.get (g, j) = some f)
    (hb : Execution.isBar f = true) : f.pc < 103 ∨ Wg0.inRole f = true := by
  have hub : ∀ fl, f.kind ≠ .ub fl := by
    obtain ⟨pc, kd⟩ := f
    rintro fl hk
    simp only at hk
    subst hk
    simp [Execution.isBar] at hb
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hf hub
  have h := state_role hJ hi
  rw [← hpc] at h
  have hwo : warp L g = warpOf L g := by
    simp only [warp, warpOf, tidOf_x_eq hp, tidOf_eq hp]
  cases h with
  | startup d n _ _ _ _ hr => exact .inl (by omega)
  | wg0 d n _ _ _ hr =>
    rcases hr with hr | ⟨hx, -⟩
    · simp only [Wg0.inRole, decide_eq_true_eq]
      exact .inr hr
    · obtain ⟨-, hk'⟩ : Wg0.Ev P L g (warpW L g) d f := hev
      unfold Wg0.EvK at hk'
      rw [hx] at hk'
      obtain ⟨pc, kd⟩ := f
      simp only at hk'
      subst hk'
      simp [Execution.isBar] at hb
  | idle s n _ hw' => exact absurd hw (by omega)
  | _ => exfalso; omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of a startup state

`startup_count`: at a startup state the thread's prefix count of warp collectives is `ncS` of the
state (`Startup/Coll.lean`), by induction along the trace: every earlier state is a startup state
(a role or a stub is never left), and a step adds a collective exactly when its event is one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- A startup state at an election site has the warp word of warp 0. -/
theorem startup_warp0 {d : Startup.D} {n : Cls → Nat} {j : Fin 2} (hJ : (table P L).J x (.inl d, n))
    (hs : d.site = .elect j) : Startup.notWarp0 d.x2 = false := by
  obtain ⟨-, hW, -⟩ := hJ
  obtain ⟨site, x1, x2⟩ := d
  simp only at hs
  subst hs
  obtain ⟨-, -, h2, h0⟩ := hW
  simp only at h2 ⊢
  rw [h2]
  simp [Startup.notWarp0, warpW, h0]
  decide

/-- The step of the thread machine from a startup state to a startup state. -/
theorem startup_next_inl {d0 d : Startup.D} {n0 n : Cls → Nat} {e : Event}
    (h : (thread P L x).toMachine.next (some (.inl d0, n0)) e = some (some (.inl d, n))) :
    Startup.succ L x d0 e = some (some d) := by
  have h1 : (thread P L x).next (.inl d0, n0) e = some (some (.inl d, n)) := h
  rw [next_startup] at h1
  cases hs : Startup.succ L x d0 e with
  | none => rw [hs] at h1; cases h1
  | some o =>
    cases o with
    | none => rw [hs] at h1; cases h1
    | some d' =>
      rw [hs] at h1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨h2, -⟩ := h1
      unfold enterTable V5.SiteMachine.enter at h2
      split at h2
      · cases h2
      · cases h2; rfl

/-- A fragment's step never returns to the startup. -/
theorem frag_next_not_inl {i : Entry} {d1 : (frag P L x i).D} {n0 n : Cls → Nat} {e : Event}
    {d : Startup.D}
    (h : (thread P L x).toMachine.next (some (.inr ⟨.inl i, d1⟩, n0)) e =
      some (some (.inl d, n))) : False := by
  have h1 : (thread P L x).next (.inr ⟨.inl i, d1⟩, n0) e = some (some (.inl d, n)) := h
  rw [next_frag] at h1
  cases hs : (frag P L x i).next d1 e with
  | none => rw [hs] at h1; cases h1
  | some o => cases o <;> rw [hs] at h1 <;> simp at h1

/-- A stub's step stops. -/
theorem stub_next_not_inl {r : Entry} {u : Unit} {n0 n : Cls → Nat} {e : Event} {d : Startup.D}
    (h : (thread P L x).toMachine.next (some (.inr ⟨.inr r, u⟩, n0)) e =
      some (some (.inl d, n))) : False := by
  have h1 : (thread P L x).next (.inr ⟨.inr r, u⟩, n0) e = some (some (.inl d, n)) := h
  rw [threadStub_next] at h1
  cases h1

/-- **At a startup state the prefix count of collectives is `ncS`.** -/
theorem startup_count (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) :
    ∀ k {d : Startup.D} {n : Cls → Nat},
      threadStateAt P L X x k = some (some (.inl d, n)) →
      ((X.tr x).take k).countP V5.Progress.isWarpColl = Startup.ncS d := by
  intro k
  induction k with
  | zero =>
    intro d n h
    rw [threadState_zero] at h
    have h' := Option.some.inj (Option.some.inj h)
    rw [thread_init] at h'
    obtain ⟨h1, -⟩ := Prod.mk.inj h'
    cases h1
    simp [Startup.ncS]
  | succ k ih =>
    intro d n h
    by_cases hk : k < (X.tr x).length
    · obtain ⟨e, he⟩ : ∃ e, X.get (x, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
      have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
        rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
      obtain ⟨⟨s, n0⟩, hσ, hJ, hi, hev⟩ := ev_state hp hX hFw he hne
      have hnext := threadState_succ (P := P) (L := L) (X := X) (g := x) (k := k) he
      rw [hσ] at hnext
      rw [hnext] at h
      rcases s with d0 | ⟨i | r, d1⟩
      · have hs := startup_next_inl h
        have hst := Startup.ncS_step hev hne (fun j hj => startup_warp0 hJ hj) hs
        rw [List.take_add_one, List.countP_append, ih hσ, hst]
        have : (X.tr x)[k]? = some e := he
        simp [this, Option.toList]
      · exact (frag_next_not_inl h).elim
      · exact (stub_next_not_inl h).elim
    · have h1 : (X.tr x).take (k + 1) = (X.tr x).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have h2 : threadStateAt P L X x (k + 1) = threadStateAt P L X x k := by
        unfold threadStateAt V5.Frame.stateAt; rw [h1]
      rw [h1]
      rw [h2] at h
      exact ih h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The following, step by step: warpgroup 1's head and its hand-offs

`head_good`: a step of warpgroup 1's head (the `setmaxnreg` at pc 1842, the shuffle at pc 1843)
keeps `JF`: the head's invariant by `Wg1.hrefNext` (its shuffle returned the launch's warp word,
`hrecv`, from `head_recv`), and at an exit the sub-role the gate passes (`subSel_pass`) starts at
its first state with its invariant at zero role counts (`Mma`/`Tma`/`Index` first states). An
undefined behaviour at the `setmaxnreg` moves the head to its shuffle with its invariant (it
counts no shuffle) and voids `fresh`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The MMA warp's first state has its invariant with no event counted. -/
theorem mma_ref0 : Mma.Ref L g Mma.init fun _ => 0 := fun _ =>
  (Mma.core_pro (d := Mma.init) ⟨rfl, nofun, nofun⟩).2 fun c _ => by
    cases c <;> simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.init, Mma.Site.pro, Mma.useAt,
      V5.ringUses, Mma.mmaIn]

theorem next_head (s : Wg1.Site) (n : Cls → Nat) (e : Event) :
    (thread P L g).next (.inr ⟨.inl .wg1, .inl s⟩, n) e =
      (Wg1.succ s e).map (Option.map fun s' =>
        (.inr ⟨.inl .wg1, enterTable (wg1HeadCode P L g)
          (wg1PartTable P L g)
          (selectRole (wg1Enter P L g) (subSel P L g)) s'⟩, V5.SiteMachine.bump cls n e)) := by
  rw [next_frag]
  rcases h : Wg1.succ s e with _ | _ | s' <;>
    simp [frag, siteTable, SiteFacts.next, warpgroupSite, Wg1.headSiteMachine, h]

/-- The first state of the sub-role an exit passes to has the invariant. -/
theorem sub_init (hp : Pre P L m) {s : Wg1.Site} {r : SubEntry} {n : Cls → Nat}
    (hR : Wg1.HRef L g s (n .shfl))
    (hx : wg1Enter P L g s = some r) (hz : n .ub = 0 → RoleZero n) (hb : 1 ≤ n .bar0)
    (hwg : wgOf L g = 1) :
    JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl r, (subFrag P L g r).init⟩⟩, n) := by
  have hsel := subSel_pass (P := P) hR hx
  simp only [subSel] at hsel
  split_ifs at hsel with hok
  cases s <;> simp only [wg1Enter, Wg1.exitOf, Option.map_some, Option.map_none,
    Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> obtain ⟨h3, -⟩ := hR
  · exact ⟨⟨hb, ⟨h3, hok, ⟨fun hu => by rw [(hz hu).1]; exact mma_ref0, Mma.siteOk_init⟩,
      fun _ h => by cases h⟩, by omega, hwg⟩, by change subBack P L g .mma Mma.init = none; rfl⟩
  · exact ⟨⟨hb, ⟨h3, hok, ⟨fun hu => by rw [(hz hu).2.1]; exact Tma.ref_init, Tma.siteOk_init⟩,
      fun _ h => by cases h⟩, by omega, hwg⟩, by change subBack P L g .tma Tma.init = none; rfl⟩
  · exact ⟨⟨hb, ⟨h3, hok, fun hu => by rw [(hz hu).2.2.1]; exact Index.ref_init hp⟩, by omega,
      hwg⟩, rfl⟩
  · exact ⟨⟨hb, ⟨h3, hok⟩, by omega, hwg⟩, rfl⟩

/-- The counts only grow. -/
theorem bump_ge (n : Cls → Nat) (e : Event) (c : Cls) : n c ≤ V5.SiteMachine.bump cls n e c :=
  Nat.le_add_right _ _

/-- **The head steps well**: from a head state with `JF`, on an event that (unless it is undefined
behaviour) has the head's shape at the head's pcs, and whose shuffle returned the launch's warp
word, the machine does not stop and the successor has `JF`. -/
theorem head_good (hp : Pre P L m) {s : Wg1.Site} {n : Cls → Nat} {e : Event}
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inl s⟩, n))
    (hev : (∀ f, e.kind ≠ .ub f) → Wg1.Ev L g s e ∧ (e.pc = 1842 ∨ e.pc = 1843))
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok → r = w32 (warpW L g)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inl s⟩, n) e := by
  obtain ⟨⟨hb, hR, h2, hwg⟩, hz⟩ := hJ
  change Wg1.HRef L g s (n .shfl) at hR
  change n .ub = 0 → RoleZero n at hz
  have hb' := Nat.le_trans hb (bump_ge n e .bar0)
  have h2' := Nat.le_trans h2 (bump_ge n e .shfl)
  unfold VFrame.StepGood
  rw [threadSite_next]
  rw [next_head]
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    have hu1 : V5.SiteMachine.bump cls n e .ub = n .ub + 1 := by simp [V5.SiteMachine.bump, cls, hf]
    have hs0 : Execution.isShfl e = false := by
      obtain ⟨pc, kd⟩ := e
      simp only at hf
      subst hf
      rfl
    cases s with
    | smr =>
      refine ⟨by simp [Wg1.succ], fun σ' h' => ?_⟩
      simp only [Wg1.succ, Option.map_some, Option.some.injEq] at h'
      subst h'
      rw [enterTable_none (by simp [selectRole, wg1Enter, Wg1.exitOf])]
      refine ⟨⟨hb', ?_, h2', hwg⟩, fun h => by omega⟩
      obtain ⟨hsh, hg1⟩ := hR
      exact ⟨by simp [V5.SiteMachine.bump, cls, hs0, hsh], hg1⟩
    | hsh => simp [Wg1.succ, hf]
    | _ => simp [Wg1.succ]
  have hu' : ∀ f, e.kind ≠ .ub f := fun f h => hu ⟨f, h⟩
  obtain ⟨hE, hpc⟩ := hev hu'
  have hz' : V5.SiteMachine.bump cls n e .ub = 0 →
      RoleZero (V5.SiteMachine.bump cls n e) := fun h0 =>
    (hz (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))).bump (.inr (by omega))
  rcases hs : Wg1.succ s e with _ | _ | s'
  · simp
  · exfalso
    cases s with
    | smr => simp [Wg1.succ] at hs
    | hsh =>
      obtain ⟨r, ok, hk⟩ := hE
      have hr := hrecv _ r ok hk
      subst hr
      simp only [Wg1.succ, hk, Wg1.dispatch] at hs
      split_ifs at hs <;> cases hs
    | _ => simp [Wg1.succ] at hs
  refine ⟨by simp, fun σ' h' => ?_⟩
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  have hR' : Wg1.HRef L g s' (V5.SiteMachine.bump cls n e .shfl) :=
    Wg1.hrefNext hp hR hE hs (fun a r ok hk => hrecv a r ok hk)
  cases hx : wg1Enter P L g s' with
  | none =>
    rw [enterTable_none (by simp [selectRole, hx])]
    exact ⟨⟨hb', hR', h2', hwg⟩, hz'⟩
  | some r =>
    have hsel := subSel_pass (P := P) hR' hx
    rw [enterTable_some (i := .inl r) (by simp [selectRole, hx, hsel])]
    exact sub_init hp hR' hx hz' hb' hwg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A released lane steps or polls and fails: the one case split of the progress classes

`NextRow.Next P L m X` is, for a maximal execution of a safe launch, what a pending released lane
does: it steps, or its trace extends consistently by an event that is no undefined behaviour
(`VProgress.NextEv`). It is proved (`Prog.nextRow`, `Top/Prog/NextRow.lean`, from `next_all`,
`Common/Export/NextAll.lean`) and splits, by the lane's next event:

* `place` (proved here, `next_place`): a next event is at a pc of the code of the role whose lane
  condition the lane meets (`Iface/Sync.lean`'s regions), or at the final `ret`;
* the quiet row of each role (`NextRow.Quiet`): a lane whose next event is at the role's pc,
  where it has no failed poll as a next event, steps. The final `ret`'s is proved
  (`Prog.tail`, `Top/Prog/Quiet.lean`) and passed to `next_cls`. It is the
  role's `released_stepsQ` / `wait_site_stepsUN` with the state taken privately, for a wait with
  every failed poll ruled out, and for every other instruction. Proved and passed to `next_cls`:
  warpgroup 2 (`Prog.dequantRow`, `Top/Prog/QuietRows.lean`), the index warp (`Prog.indexRow`,
  `QuietIndex.lean`), the TMA warp (`Prog.tmaRow`, `QuietTma.lean`), warpgroup 1 (`Prog.wg1Row`,
  `QuietWg1.lean`), the MMA warp (`Prog.mmaRow`, `QuietMma.lean`), the startup
  (`Prog.startupRow`, `QuietStartup.lean`) and warpgroup 0 (`Prog.wg0Row`, `QuietWg0.lean`).

`WaitRows P L m X` bundles the wait-step rows of the roles that poll (`NextRow.Wait`), the way a
failed-poll class steps a lane once its channel blocks it; the MMA lane's is proved
(`mma_wait`, `Common/Export.lean`).

`next_cls` joins them: a pending released lane steps, or its next event is a failed poll. A
failed poll is a progress class by its channel (`Top/Prog/Classes.lean`). The rows are proved
under `Follow`, from the roles' trace-level exports (`<role>_next`, `<role>_wait`).

Not proved generally here: a quiet row covers named-barrier and collective next events, which
step only with the other lanes (`Descent.released_stepsQ` needs `(opKind ins.op).Rest = false`),
and a successful wait needs its object's final state (`wait_site_stepsUN`'s `hfin`), which is the
polled object's initialization record: both are role facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- Lane `g`'s next event can be a failed poll at `pc`. -/
@[expose]
def FailsAt (L : Launch) (m : Mem0) (X : Execution) (g pc : Nat) : Prop :=
  ∃ l q sc, VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩

/-- **The quiet row of a role** (`At`: its pcs and lane condition): a pending released lane of a
maximal execution of a safe launch, whose next event is at a pc of the role where no failed poll
is a next event, steps. -/
@[expose]
def NextRow.Quiet (P : Params) (L : Launch) (m : Mem0) (X : Execution)
    (At : Nat → Nat → Prop) : Prop :=
  SafeGoal kernel Assumptions.all L m → Maximal L kernel Assumptions.all m X →
    ∀ {g : Nat} {e : Event}, V5.Frame.Pending L X g → Step.Released L X g →
    VProgress.NextEv L kernel Assumptions.all m X g e → (∀ f, e.kind ≠ .ub f) → At g e.pc →
    ¬ FailsAt L m X g e.pc → V5.Progress.Steps (timed P L) m X (.thread g)

/-- **A pending released lane steps or has a next event**, for one execution: a maximal
execution of a safe launch, a pending released lane steps, or has a next event without undefined
behaviour. -/
@[expose]
def NextRow.Next (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop :=
  SafeGoal kernel Assumptions.all L m → Maximal L kernel Assumptions.all m X →
    ∀ {g : Nat}, V5.Frame.Pending L X g → Step.Released L X g →
    V5.Progress.Steps (timed P L) m X (.thread g) ∨
      ∃ e, VProgress.NextEv L kernel Assumptions.all m X g e ∧ ∀ f, e.kind ≠ .ub f

/-- **The wait-step row of a role** (`lane-rules`, rule 2 (b)): a pending released lane of a
maximal execution of a safe launch, whose next event is a failed poll of `l` with parity `q` at a
pc of the role, steps when the channel blocks it as `VProgress.WaitBlk` states. -/
@[expose]
def NextRow.Wait (P : Params) (L : Launch) (m : Mem0) (X : Execution)
    (At : Nat → Nat → Prop) : Prop :=
  SafeGoal kernel Assumptions.all L m → Maximal L kernel Assumptions.all m X →
    ∀ {g pc q : Nat} {l : Loc} {sc : MbarScope}, V5.Frame.Pending L X g → Step.Released L X g →
    At g pc → VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩ →
    VProgress.WaitBlk (timed P L) X g l q → V5.Progress.Steps (timed P L) m X (.thread g)

/-- **The wait-step rows of the roles that poll**, for one execution. -/
structure WaitRows (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- (lane W1) Warpgroup 0. -/
  wg0 : NextRow.Wait P L m X (Wg0At L)
  /-- (lane A) The TMA lane. -/
  tma : NextRow.Wait P L m X (TmaAt L)
  /-- (lane A) The index warp. -/
  index : NextRow.Wait P L m X (IndexAt L)
  /-- (lane D) The dequantization warpgroup. -/
  dequant : NextRow.Wait P L m X (DequantAt L)

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **Where a next event is**: at a pc of the code of the role whose lane condition the lane
meets, or at the final `ret`. -/
theorem next_place (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f) :
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc ∨ e.pc = 3611 := by
  obtain ⟨σ, -, hJ, hi, -, hpc⟩ := next_state hp hFw hn hub
  rw [hpc]
  exact place_state hp hJ hi

/-- **A pending released lane steps, or its next event is a failed poll.** -/
theorem next_cls (hp : Pre P L m) (hFw : Follow P L X) (hN : NextRow.Next P L m X)
    (htail : NextRow.Quiet P L m X fun _ pc => pc = 3611)
    (hdeq : NextRow.Quiet P L m X (DequantAt L)) (hix : NextRow.Quiet P L m X (IndexAt L))
    (htma : NextRow.Quiet P L m X (TmaAt L)) (hwg1 : NextRow.Quiet P L m X (Wg1At L))
    (hmma : NextRow.Quiet P L m X (MmaAt L)) (hwg0 : NextRow.Quiet P L m X (Wg0At L))
    (hst : NextRow.Quiet P L m X fun _ pc => StartupAt pc)
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  rcases hN hs hmax hpd hrel with h | ⟨e, hn, hub⟩
  · exact .inl h
  by_cases hf : FailsAt L m X g e.pc
  · exact .inr ⟨_, hf⟩
  refine .inl ?_
  rcases next_place hp hFw hn hub with h | h | h | h | h | h | h | h
  · exact hst hs hmax hpd hrel hn hub h hf
  · exact hwg0 hs hmax hpd hrel hn hub h hf
  · exact hwg1 hs hmax hpd hrel hn hub h hf
  · exact hmma hs hmax hpd hrel hn hub h hf
  · exact htma hs hmax hpd hrel hn hub h hf
  · exact hix hs hmax hpd hrel hn hub h hf
  · exact hdeq hs hmax hpd hrel hn hub h hf
  · exact htail hs hmax hpd hrel hn hub h hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The following, step by step: the steps' premises from the trace

The induction of `Common/FollowProof.lean` (`VFrame.followedOn` along `VFrame.lexOrder` of the warp
collectives up to an event) gives at an event `(g, k)` its state `σ` with `JF` and that no event
of a launched thread before it in that order is bad (`Prev`). This file feeds the startup's and the
head's good steps (`startup_good`, `head_good`) from it:

* the event's shape and pc: at a startup state from the strict glue (`startup_ev`), at a head
  state (no undefined behaviour) from the site the event fired at (`thread_fired_site`) and the
  shape table (`shapeOk`);
* the shuffles' words: `startup_recv` and `head_recv` take the lanes of the warp followed up to the
  event (`VFrame.GoodUpTo`), which `Prev` gives through `VFrame.upTo_of_lt` (`upTo_prev`).

The read-back at pc 92 needs nothing: the startup follows every value it returns
(`Startup.afterLd`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {X : Execution}

/-- No event of a launched thread before `i` in the induction's order is bad. -/
@[expose]
def Prev (P : Params) (L : Launch) (X : Execution) (i : EvId) : Prop :=
  ∀ j, VFrame.lexOrder (VFrame.collUpTo X) j i → j.1 < L.threads →
    ¬ VFrame.Bad (threadSite P L) (JF P L) X j

/-- **The lanes of the warp are followed up to a collective** with the role table's invariant. -/
theorem upTo_prev {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hc : VFrame.isColl e = true) (hprev : Prev P L X (g, k)) :
    VFrame.GoodUpTo (threadSite P L) (table P L).J X (g % L.block / 32)
      (((X.tr g).take k).countP VFrame.isColl) := by
  intro h j hh hj
  obtain ⟨h1, h2⟩ := VFrame.upTo_of_lt (C := threadSite P L) (J := JF P L)
    (fun _ => jf_init) he hc (fun i hi hw => hprev i (.inl hi) hw.1) h j hh hj
  exact ⟨h1, fun d hd => (h2 d hd).1⟩

/-- A shuffle is a warp collective. -/
theorem isColl_shfl {pc : Nat} {md : ShflMode} {a : Value} {b c : Nat} {r : Value} {ok : Bool} :
    VFrame.isColl ⟨pc, .shfl md a b c r ok⟩ = true := by
  simp [VFrame.isColl, Execution.isShfl]

/-- **A startup step is good**, fed from the trace. -/
theorem startup_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {k : Nat} {d : Startup.D} {n : Cls → Nat} {e : Event}
    (he : X.get (g, k) = some e) (hσ : threadStateAt P L X g k = some (some (.inl d, n)))
    (hJ : JF P L g (.inl d, n)) (hprev : Prev P L X (g, k)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inl d, n) e := by
  obtain ⟨hJ1, hz⟩ := hJ
  obtain ⟨hev, hpc, hx⟩ := startup_ev hp hX he hσ
  have hx' : Startup.exitOf d = none := by simpa [startupEnter] using hx
  refine startup_good hp hJ1 hz hev (hpc ▸ startup_pc_le hx) (fun a r ok hk => ?_)
  obtain ⟨j, hj⟩ := (Startup.ev_coll hev hx').2 _ _ _ _ _ _ hk
  have hW := hJ1.2.1
  unfold Startup.RefW at hW
  rw [hj] at hW
  obtain ⟨hsh, -⟩ := hW
  have hc : VFrame.cnt X Execution.isShfl g k = j.val := by
    rw [← hsh]
    exact (state_count hσ .shfl).symm
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rw [hsh]
  exact startup_recv hp hX he hc (upTo_prev he isColl_shfl hprev)

/-- The head's sites at its states: the `setmaxnreg` and the shuffle. -/
theorem head_pc {s : Wg1.Site} (hx : wg1Enter P L g s = none) :
    Wg1.Site.pc P L g s = 1842 ∨ Wg1.Site.pc P L g s = 1843 := by
  cases s <;> simp [wg1Enter, Wg1.exitOf, Wg1.Site.pc] at hx ⊢

/-- **A head step is good**, fed from the trace. -/
theorem head_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {k : Nat} {s : Wg1.Site} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg1, .inl s⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inl s⟩, n)) (hprev : Prev P L X (g, k)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inl s⟩, n) e := by
  have hsite : (∀ f, e.kind ≠ .ub f) →
      Wg1.Ev L g s e ∧ (e.pc = 1842 ∨ e.pc = 1843) ∧ wg1Enter P L g s = none := by
    intro hu
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
      thread_fired_site hp hX he hσ hu
    have hev := (shapeOk hp (fun _ => True)).shape g trivial _ t ins e o hJ.1 hat hi hc hf
    have hx := selectRole_none.mp hi.2
    rw [EventFrame.fires_source_pc hf]
    exact ⟨hev, head_pc hx, hx⟩
  refine head_good hp hJ (fun hu => ⟨(hsite hu).1, (hsite hu).2.1⟩) fun a r ok hk => ?_
  obtain ⟨hev, -, hx⟩ := hsite fun f h => by rw [hk] at h; cases h
  obtain ⟨⟨-, hR, -, hwg⟩, -⟩ := hJ
  change Wg1.HRef L g s (n .shfl) at hR
  have hs : s = .hsh := by
    cases s <;> simp only [Wg1.Ev] at hev <;> simp only [wg1Enter, Wg1.exitOf, Option.map_some,
      reduceCtorEq] at hx
    · obtain ⟨inst, hk'⟩ := hev
      rw [hk] at hk'
      cases hk'
    · rfl
  subst hs
  obtain ⟨hsh, -⟩ := hR
  have hc : VFrame.cnt X Execution.isShfl g k = 2 := by
    rw [← hsh]
    exact (state_count hσ .shfl).symm
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  exact head_recv hp hX he hc hwg (upTo_prev he isColl_shfl hprev)

/-- No undefined behaviour while the bumped count of the class `.ub` is zero. -/
theorem not_ub_of_bump {n : Cls → Nat} {e : Event} (h0 : V5.SiteMachine.bump cls n e .ub = 0) :
    ∀ f, e.kind ≠ .ub f := fun f hf => by
  simp [V5.SiteMachine.bump, cls, hf] at h0

/-- An event that is no undefined behaviour, at a state with the table's invariant, has the
table's shape. -/
theorem ev_of_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {σ : (thread P L g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some σ)) (hJ : (table P L).J g σ)
    (hu : ∀ f, e.kind ≠ .ub f) : (table P L).Ev g σ e := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hu
  exact (shapeOk hp (fun _ => True)).shape g trivial _ t ins e o hJ hat hi hc hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The idle code's length loads have their pointers set

The idle code is at its top-k length load only when the top-k pointer is set and at its extra
length load only when the extra pointer is set (`idleOk`, kept along the thread by `idle_ok`):
the first state `idleFirst` and the step after the top-k load (`idleAfterA`) test the pointers,
and no other step goes to a length load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The pointer a length load of the idle code reads through is set.** -/
@[expose]
def idleOk (P : Params) : IdleSite → Prop
  | .ldA => eqz64 (pw8 (P.topkLenBase.getD 0)) = false
  | .ldB => eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false
  | _ => True

private theorem ok_after (P : Params) : idleOk P (idleAfterA P) := by
  unfold idleAfterA
  cases h : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) <;> simp [idleOk, h]

/-- The idle code's first state has its pointer set. -/
theorem idleOk_first (P : Params) (L : Launch) (g : Nat) : idleOk P (idleFirst P L g) := by
  unfold idleFirst
  split
  · trivial
  · split
    · exact ok_after P
    · rename_i h
      simpa [idleOk] using h

/-- A step of the idle code keeps `idleOk`. -/
theorem idleOk_step {s s' : IdleSite} {e : Event} (h : Wg1.isucc P s e = some (some s')) :
    idleOk P s' := by
  cases s <;> simp only [Wg1.isucc, Wg1.idleNext, Wg1.afterNc] at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ok_after P
      · cases h
    · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        trivial
      · cases h
    · cases h
  · simp only [Option.some.injEq] at h
    subst h
    trivial
  · cases h

/-- The idle states with `idleOk`. -/
@[expose]
def IdleOkR (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  ∀ s n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n) → idleOk P s

/-- Warpgroup 1's head enters the idle code at its first state. -/
private theorem enter_sub {p : (wg1HeadCode P L g).D} {d : IdleSite}
    (h : V5.SiteMachine.enter (Wg1.headSiteMachine .deferred P L g) (wg1Parts P L g)
      (selectRole (wg1Enter P L g) (subSel P L g)) p = .inr ⟨.inl .idle, d⟩) :
    idleOk P d := by
  unfold V5.SiteMachine.enter at h
  split at h
  · rename_i i _
    simp only [Sum.inr.injEq] at h
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h
      obtain ⟨-, h2⟩ := h
      cases eq_of_heq h2
      exact idleOk_first P L g
    | inr r => simp at h
  · simp at h

/-- The startup enters warpgroup 1 at its first state. -/
private theorem enter_top {s : (startupCode P L g).D} {d : IdleSite} {n n' : Cls → Nat}
    (h : (enterTable (startupCode P L g) (threadPartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) s, n) =
      (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n')) : idleOk P d := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨h1, -⟩ := h
    rename_i i _
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h1
      obtain ⟨-, h2⟩ := h1
      exact enter_sub (eq_of_heq h2)
    | inr r => simp at h1
  · simp at h

/-- **The idle code's states have `idleOk`.** -/
theorem idle_ok {k : Nat} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) : IdleOkR P L g σ := by
  refine region_stays_ev (IdleOkR P L g) (j := 0) ?_ (threadState_zero ..) ?_ k
    (Nat.zero_le k) σ hσ
  · rintro i ⟨s | ⟨r, x⟩, n⟩ σ' f - hσi hR hf hn d' n' rfl
    · change (thread P L g).next (Sum.inl s, n) f = _ at hn
      rw [next_startup] at hn
      cases hs : Startup.succ L g s f with
      | none => simp [hs] at hn
      | some o =>
        cases o with
        | none => simp [hs] at hn
        | some s' =>
          simp only [hs, Option.map_some, Option.some.injEq] at hn
          exact enter_top hn
    · rw [thread_next_part] at hn
      rcases hs : (threadParts P L g r).next x f with _ | _ | a
      · rw [hs] at hn
        cases hn
      · rw [hs] at hn
        cases hn
      rw [hs] at hn
      have hpart := Sum.inr.inj (congrArg Prod.fst (Option.some.inj (Option.some.inj hn)))
      have hr : r = .inl .wg1 := congrArg Sigma.fst hpart
      subst r
      obtain ⟨-, hdata⟩ := Sigma.mk.inj_iff.mp hpart
      cases eq_of_heq hdata
      rcases x with h0 | ⟨j, d⟩
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, -, a1, rfl, ha⟩ := hs
        exact enter_sub ha
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, hj, a1, rfl, ha⟩ := hs
        unfold V5.SiteMachine.backEnter at ha
        split at ha
        · exact enter_sub ha
        · obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Sum.inr.inj ha)
          cases eq_of_heq h2
          exact idleOk_step hj
  · rintro d n h
    exact enter_top (s := (startupCode P L g).init) (n := fun _ => 0) h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane won its election

The MMA instance of `Common/SubWon.lean`. A lane of warp 4 that loses the election at pc 1853 is
handed back to warpgroup 1's idle code (`lose_idle`), so a lane with an event of the MMA code after
the election won it (`mma_won`): an earlier event of the lane is the election with the full mask
whose leader is the lane's own index. Nor does it leave the MMA code after the election (`PostR`,
`post_next`): a later state or event of a lane with an event there is the role's (`post_state`,
`post_at`). For the MMA role's exports (`Mma/Export/{Elect,Count,Time}.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A lane that loses the election enters the idle region.** -/
theorem lose_idle {d : Mma.D} {n : Cls → Nat} (hs : d.site = .elect) {pc mk inst ld : Nat}
    (hld : PTX.laneOf L g ≠ ld) {σ' : (thread P L g).D}
    (hn : (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n))
      ⟨pc, .elect mk inst ld⟩ = some (some σ')) : IdleR σ' := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  rw [thread_next_part] at hn
  simp only [Mma.succ, hld, ↓reduceIte, Option.map_some] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  cases hok : subOk L g .idle <;>
    simp [V5.SiteMachine.backEnter, subBack, V5.SiteMachine.enter, selectRole,
      wg1Enter, Wg1.exitOf, subSel,
      hok, IdleR]

/-- An MMA event after pc 1853 is not the election's. -/
private theorem not_elect {d : Mma.D} (hE : Mma.Ev L g d e) (hr : 1853 < e.pc) :
    d.site ≠ .elect := by
  intro h
  have h1 := hE.1
  rw [h] at h1
  simp only [Mma.Site.pc] at h1
  omega

/-- **A lane at an MMA state after the election, with one election counted, won it**: an
earlier event of the lane is the election at pc 1853 with the full mask whose leader is the
lane's index. -/
theorem mma_won_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {d : Mma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (h1 : n (.mma .elect) = 1) :
    ∃ j < k, ∃ inst, X.get (g, j) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ := by
  have h2 := state_count hσ (.mma .elect)
  simp only at h2
  rw [h2] at h1
  obtain ⟨f, hf, hcl⟩ := List.countP_pos_iff.mp (by rw [h1]; exact Nat.one_pos)
  obtain ⟨j, hjk, hj⟩ := get_lt_of_mem_take hf
  obtain ⟨pc, kd⟩ := f
  have hk : ∃ mk inst ld, kd = .elect mk inst ld ∧ 1853 ≤ pc ∧ pc ≤ 2160 := by
    cases kd with
    | elect mk inst ld =>
      simp only [cls, Mma.cls, Mma.inRole, Bool.and_eq_true, decide_eq_true_eq] at hcl
      exact ⟨mk, inst, ld, rfl, hcl.1⟩
    | wait l q ok a sc => cases ok <;> simp [cls, Mma.cls, Mma.kindOf] at hcl
    | tc t => cases t <;> simp [cls, Mma.cls, Mma.kindOf] at hcl
    | _ => simp [cls, Mma.cls, Mma.kindOf] at hcl
  obtain ⟨mk, inst, ld, rfl, hpc1, hpc2⟩ := hk
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  have hrj : 1850 ≤ pc ∧ pc < 2162 := ⟨by omega, by omega⟩
  obtain ⟨dj, nj, rfl, -, hEj, hlj, -⟩ := mma_state hJj hij hevj hpcj hrj
  obtain ⟨hsj, rfl, rfl⟩ := Mma.ev_elect hlj hEj
  refine ⟨j, hjk, inst, ?_⟩
  rw [won_of hj hjk hσj hσ (fun h => h)
    (fun h => by simp [V5.SiteMachine.toMachine, Mma.succ, hsj] at h)
    fun hld _ h => lose_idle hsj hld h]
  exact hj

/-- **A lane with an event of the MMA code after the election won it**: an earlier event of the
lane is the election at pc 1853 with the full mask whose leader is the lane's index. -/
theorem mma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ j < k, ∃ inst, X.get (g, j) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, -, -⟩ := mma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  have hu : n (.mma .ub) = 0 := (state_count hσ (.mma .ub)).trans (take_noUb hX he)
  exact mma_won_of hp hX hFw hσ (Mma.elect_one (hR (state_ub hX hσ he) hu) (not_elect hE hr.1))

/-- The MMA states after the election: no hand-back. -/
@[expose]
def PostR : (thread P L g).D → Prop := SubR .mma fun d => Mma.Post d.site

/-- **The thread machine stays in the MMA code after the election.** -/
theorem post_next {σ σ' : (thread P L g).D} (h : PostR σ) {f : Event}
    (hn : (thread P L g).toMachine.next (some σ) f = some (some σ')) : PostR σ' :=
  sub_next (j := .mma) (Q := fun d : Mma.D => Mma.Post d.site) (fun {d a f} hd ha =>
    have hp : Mma.Post a.site := Mma.succ_post (P := P) (L := L) (g := g) (d := d) (f := f) hd ha
    ⟨hp, by simp [subBack, hp.2 _]⟩) h hn

/-- The later state, before any undefined behaviour of the lane. -/
private theorem post_core (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j i : Nat} {e0 : Event}
    (he0 : X.get (g, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr : 1853 < e0.pc ∧ e0.pc < 2162) (hji : j ≤ i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ))
    (hu : σ.2 .ub = 0) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) ∧
      Mma.Ref L g d (fun c => ((X.tr g).take i).countP (Mma.cls c)) ∧ Mma.Post d.site := by
  obtain ⟨σ0, hσ0, hJ0, hi0, hev0, hpc0⟩ := ev_at hp hX hFw he0 hu0
  obtain ⟨d0, n0, rfl, -, hE0, hl0, -⟩ := mma_state hJ0 hi0 hev0 hpc0 ⟨by omega, hr.2⟩
  have hJ := (follow_iff.mp hFw g (V5.Frame.lt_of_get hX he0) i).2 σ hσ
  obtain ⟨d, n, rfl, hP⟩ :=
    region_stays PostR post_next hσ0 ⟨d0, n0, rfl, not_elect hE0 hr.1, hl0⟩ i hji σ hσ
  obtain ⟨-, ⟨-, -, ⟨hR, -⟩, -⟩, -, -⟩ := hJ
  have hc : ∀ c, n c = ((X.tr g).take i).countP (cls c) := state_count hσ
  have hR := hR hu
  simp only [hc] at hR
  exact ⟨d, n, rfl, hR, hP⟩

/-- **A later state of a lane with an event of the MMA code after the election** is an MMA
state after the election with the reference invariant at the lane's prefix counts (in an
execution without undefined behaviour). -/
theorem post_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {j i : Nat} {e0 : Event}
    (he0 : X.get (g, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr : 1853 < e0.pc ∧ e0.pc < 2162) (hji : j ≤ i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) ∧
      Mma.Ref L g d (fun c => ((X.tr g).take i).countP (Mma.cls c)) ∧ Mma.Post d.site :=
  post_core hp hX hFw he0 hu0 hr hji hσ ((state_count hσ .ub).trans
    (List.countP_eq_zero.mpr fun f hf hcl => hnu (by
      obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
      obtain ⟨pc, kd⟩ := f
      cases kd <;> simp [cls] at hcl
      exact ⟨(g, j), pc, _, hj⟩)))

/-- **A later event of a lane in the MMA code after the election** is fired from an MMA state
after the election, with the role's reference invariant at the lane's prefix counts. -/
theorem post_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j : Nat} {e0 : Event} (he0 : X.get (g, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr : 1853 < e0.pc ∧ e0.pc < 2162) (hjk : j ≤ k)
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      Mma.Post d.site := by
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hP⟩ := post_core hp hX hFw he0 hu0 hr hjk hσ (state_ub hX hσ he)
  exact ⟨d, hR, hev, hP⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # No undefined behaviour in a lane's prefix

`NoUbBefore X x K`: none of the first `K` events of lane `x` is undefined behaviour. It holds for
the events before any event of the lane (`noUbBefore_of_get`: an undefined-behaviour event is the
thread's last), so a fact about a lane's states up to an event needs no global hypothesis. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **The first `K` events of lane `x` are no undefined behaviour.** -/
@[expose]
def NoUbBefore (X : Execution) (x K : Nat) : Prop :=
  ∀ j < K, ∀ pc fl, X.get (x, j) ≠ some ⟨pc, .ub fl⟩

theorem noUbBefore_of_noUb (h : ¬ HasUb X) {K : Nat} : NoUbBefore X x K :=
  fun j _ pc fl hg => h ⟨(x, j), pc, fl, hg⟩

theorem noUb_kind (hnu : ¬ HasUb X) {k : Nat} {e : Event} (he : X.get (x, k) = some e) :
    ∀ f, e.kind ≠ .ub f := fun f hf => by
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hnu ⟨_, _, _, he⟩

theorem NoUbBefore.mono {K K' : Nat} (h : NoUbBefore X x K) (hk : K' ≤ K) : NoUbBefore X x K' :=
  fun j hj => h j (by omega)

/-- The event at a position below the bound is no undefined behaviour. -/
theorem NoUbBefore.ne {K j : Nat} {e : Event} (h : NoUbBefore X x K) (hj : j < K)
    (he : X.get (x, j) = some e) : ∀ f, e.kind ≠ .ub f := fun f hf =>
  h j hj e.pc f (by rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf])

/-- **No event before a lane's event is undefined behaviour** (it would be the lane's last). -/
theorem noUbBefore_of_get (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    (he : X.get (x, k) = some e) : NoUbBefore X x k := by
  intro j hj pc fl hg
  have h0 := take_noUb_of (c := fun f : Event => match f.kind with | .ub _ => true | _ => false)
    (fun f hf => by
      obtain ⟨pc, kd⟩ := f
      cases kd <;> simp at hf
      exact ⟨_, rfl⟩) hX he
  have hmem : (⟨pc, .ub fl⟩ : Event) ∈ (X.tr x).take k := by
    refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
    rw [List.getElem?_take_of_lt hj]
    exact hg
  exact (List.countP_eq_zero.mp h0) _ hmem rfl

/-- **No lane of warps 0 to 3 has an undefined-behaviour event**: what the startup's and
warpgroup 0's leaves give. The facts about warpgroup 0's lanes (`Common/Wg0*`) need no more of
`¬ HasUb X`. -/
@[expose]
def NoUbWg0 (L : Launch) (X : Execution) : Prop :=
  ∀ y, MbarRow.warp L y < 4 → ∀ j pc fl, X.get (y, j) ≠ some ⟨pc, .ub fl⟩

theorem noUbWg0_of_noUb (L : Launch) (h : ¬ HasUb X) : NoUbWg0 L X :=
  fun _ _ j pc fl hg => h ⟨(_, j), pc, fl, hg⟩

/-- **No event of warps 0 to 3 that has a successor in its lane is undefined behaviour**: the
part of `NoUbWg0` a consistent execution has (`noUbInner`); the last event's kind is the claim's
own. -/
@[expose]
def NoUbInner (L : Launch) (X : Execution) : Prop :=
  ∀ y, MbarRow.warp L y < 4 → ∀ j pc fl, j + 1 < (X.tr y).length →
    X.get (y, j) ≠ some ⟨pc, .ub fl⟩

theorem NoUbWg0.inner {L : Launch} (h : NoUbWg0 L X) : NoUbInner L X :=
  fun y hy j pc fl _ => h y hy j pc fl

theorem noUbInner {L : Launch} {m : Mem0} (hX : Consistent L kernel Assumptions.all m X) :
    NoUbInner L X := fun y _ j pc fl hj hg =>
  noUbBefore_of_get hX (k := j + 1) (x := y) (e := (X.tr y)[j + 1])
    (List.getElem?_eq_getElem hj) j (Nat.lt_succ_self _) pc fl hg

/-- A global absence of undefined behaviour is used where the warps 0 to 3's is asked for. -/
instance (L : Launch) (h : ¬ HasUb X) : CoeDep (¬ HasUb X) h (NoUbWg0 L X) :=
  ⟨noUbWg0_of_noUb L h⟩

instance (L : Launch) (h : ¬ HasUb X) : CoeDep (¬ HasUb X) h (NoUbInner L X) :=
  ⟨(noUbWg0_of_noUb L h).inner⟩

/-- The event at `w` is no undefined behaviour. -/
@[expose]
def NonUbAt (X : Execution) (w : EvId) : Prop := ∀ e, X.get w = some e → ∀ f, e.kind ≠ .ub f

/-- **A lane has no undefined-behaviour event before position `i`.** -/
@[expose]
def LaneUbFree (X : Execution) (y i : Nat) : Prop :=
  ∀ j < i, ∀ pc fl, X.get (y, j) ≠ some ⟨pc, .ub fl⟩

/-- A global absence of undefined behaviour is used where a lane's prefix is asked for. -/
instance (h : ¬ HasUb X) (y i : Nat) : CoeDep (¬ HasUb X) h (LaneUbFree X y i) :=
  ⟨fun j _ pc fl hg => h ⟨(y, j), pc, fl, hg⟩⟩

theorem LaneUbFree.of_noUbWg0 {L : Launch} {y : Nat} (h : NoUbWg0 L X)
    (hw : MbarRow.warp L y < 4) (i : Nat) :
    LaneUbFree X y i := fun j _ pc fl => h y hw j pc fl

/-- The events through an event are no undefined behaviour when it and those before it are none. -/
theorem LaneUbFree.succ {y k : Nat} {e : Event} (h : LaneUbFree X y k) (he : X.get (y, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) : LaneUbFree X y (k + 1) := fun j hj pc fl hg => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
  · exact h j h' pc fl hg
  · rw [he] at hg
    exact hub fl (by rw [Option.some.inj hg])

theorem LaneUbFree.mono {y i n : Nat} (h : LaneUbFree X y n) (hi : i ≤ n) : LaneUbFree X y i :=
  fun j hj => h j (by omega)

/-- A lane without undefined behaviour in its events before the last has none before any
position below its length. -/
theorem LaneUbFree.of_inner {L : Launch} {y : Nat} (h : NoUbInner L X)
    (hw : MbarRow.warp L y < 4) {i : Nat} (hi : i < (X.tr y).length) : LaneUbFree X y i :=
  fun j hj pc fl => h y hw j pc fl (by omega)

/-- The event of a lane of warps 0 to 3 with a successor is no undefined behaviour. -/
theorem NoUbInner.kind {L : Launch} (h : NoUbInner L X) (hw : MbarRow.warp L x < 4) {k : Nat}
    {e : Event} (he : X.get (x, k) = some e) (hs : k + 1 < (X.tr x).length) :
    ∀ f, e.kind ≠ .ub f := fun f hf =>
  h x hw k e.pc f hs (by rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf])

/-- A lane without undefined behaviour in all its events has none before any position. -/
theorem LaneUbFree.all {y : Nat} (h : LaneUbFree X y (X.tr y).length) (i : Nat) :
    LaneUbFree X y i := fun j _ pc fl hg => by
  by_cases hj : j < (X.tr y).length
  · exact h j hj pc fl hg
  · have := List.getElem?_eq_none (Nat.not_lt.mp hj)
    simp only [Execution.get] at hg
    rw [this] at hg
    cases hg
/-- **An event of a lane that has a later event is no undefined behaviour.** -/
theorem noUb_kind_of_lt (hX : Consistent L kernel Assumptions.all m X) {j k : Nat} {e : Event}
    (he : X.get (x, j) = some e) (hjk : j < k) (hk : k < (X.tr x).length) :
    ∀ f, e.kind ≠ .ub f :=
  (noUbBefore_of_get hX (e := (X.tr x)[k]) (List.getElem?_eq_getElem hk)).ne hjk he

theorem LaneUbFree.ne {y i j : Nat} {e : Event} (h : LaneUbFree X y i) (hj : j < i)
    (he : X.get (y, j) = some e) : ∀ f, e.kind ≠ .ub f := NoUbBefore.ne h hj he

/-- **A lane with an exit event has no undefined behaviour**: the exit is its last event. -/
theorem LaneUbFree.of_exit {L : Launch} {y j pc : Nat}
    (hX : Consistent L kernel Assumptions.all m X) (hy : y < L.threads)
    (he : X.get (y, j) = some ⟨pc, .exit⟩) : LaneUbFree X y (X.tr y).length :=
  fun i hi pc' fl hg => by
    have hl := Execution.exit_last hX hy he
    rcases Nat.lt_or_ge i j with h | h
    · exact noUbBefore_of_get hX he i h pc' fl hg
    · obtain rfl : i = j := by omega
      rw [he] at hg
      cases hg

/-- The event of a lane of warps 0 to 3 is no undefined behaviour. -/
theorem NoUbWg0.kind {L : Launch} (h : NoUbWg0 L X) (hw : MbarRow.warp L x < 4) {k : Nat}
    {e : Event} (he : X.get (x, k) = some e) : ∀ f, e.kind ≠ .ub f := fun f hf =>
  h x hw k e.pc f (by rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf])

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
/-! # The election and softmax vote templates use full warp masks

`elect_tmpl_shape`: the template of an `elect.sync` whose mask operand reads as all 32 lanes is
the election over the full mask (its static part is `.elect 4294967295`). For a state waiting at
one of the eight elections (pcs 16, 31, 1350, 1507, 1664, 1822, 1853, 2165), the mask register
holds `-1` by the role's facts (`startup_elect_tmpl`, `w0_elect_tmpl`, `mma_elect_tmpl`,
`tma_elect_tmpl`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- An election with a certified instruction and a full mask has the full-warp shape. -/
private theorem elect_tmpl_shape {A : List Assumption} {L : Launch} {g pc : Nat}
    {K : Kernel} {t : TState} {ins : Instr} {gd : Option (Nat × Bool)}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {ty : Option DType} {bits : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcert : K.code[pc]? = some ⟨gd, .warp ⟨.elect, ty, [dst, some p], [], some mask⟩⟩)
    (hm : readBits L g t 32 mask = .ok bits) (hb : bits.toNat = 2 ^ 32 - 1) :
    V5.Progress.tmplShape (eventTmpl A L g t ins.op) = some (.elect 4294967295) := by
  have hl : PTX.laneOf L g < 32 := by simp only [PTX.laneOf]; omega
  have ht : (2 ^ 32 - 1).testBit (PTX.laneOf L g) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hl
  rw [V5.tmpl_elect hc hcert hm ⟨hl, hb.symm ▸ ht⟩, hb]
  rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CollElectMma.lean
/-! # The MMA warp's election waits with the full mask (`mma_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The MMA warp's election site** waits with the full mask. -/
theorem mma_elect_tmpl (d : D) (hs : d.site = .elect) :
    ∀ t ins, (sites P L g).AtD d t → kernel.code[(sites P L g).pc d]? =
      some ins → V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins hat hc
  have hF := hat.2.2.2.2
  exact elect_tmpl_shape hc Shard3.code_elect_6
    (readBits32_reg (holds_mem hF (mem_factsFrom
      (show Regs.reg_elect_6_val ∈ Regs.liveBefore Shard3.pc_elect_6 from by decide)))) (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
end

public section
-- Merged from CollElectSt.lean
/-! # The startup's elections wait with the full mask (`startup_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-- **The startup's election sites** (pcs 16 and 31) wait with the full mask. -/
theorem startup_elect_tmpl (j : Fin 2) (x1 x2 : BitVec 64) :
    ∀ t ins, AtFacts L g ⟨.elect j, x1, x2⟩ t → (siteMachine L g).inv ⟨.elect j, x1, x2⟩ →
      kernel.code[(siteMachine L g).pc ⟨.elect j, x1, x2⟩]? = some ins →
      V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  intro t ins hat _ hc
  fin_cases j
  · exact elect_tmpl_shape hc Shard0.code_elect_0
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom (by cert_reg_mem)))) (by decide)
  · exact elect_tmpl_shape hc Shard0.code_elect_1
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom (by cert_reg_mem)))) (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from CollElectTma.lean
/-! # The TMA warp's election waits with the full mask (`tma_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The TMA warp's election site** waits with the full mask. -/
theorem tma_elect_tmpl (d : D) (hs : d.site = .elect) :
    ∀ t ins, (sites P L g).AtD d t → kernel.code[(sites P L g).pc d]? =
      some ins → V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  tma_state d
  cases hs
  intro t ins hat hc
  have hF := hat.2.2.2.2
  exact elect_tmpl_shape hc Shard4.code_elect_7
    (readBits32_reg (holds_mem hF (mem_factsFrom
      (show Regs.reg_elect_7_val ∈ tmaLive Shard4.pc_elect_7 from by decide)))) (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
end

public section
-- Merged from CollElectW0.lean
/-! # Warpgroup 0's elections wait with the full mask (`w0_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **Warpgroup 0's output election sites** wait with the full mask. -/
theorem w0_elect_tmpl (d : D) (hs : ∃ c, d.site = .oel c) :
    ∀ t ins, (Control.sites P L g w).AtD d t → (Control.sites P L g w).inv d →
      kernel.code[(Control.sites P L g w).pc d]? =
      some ins → V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  all_goals intro t ins hat _ hc
  · exact elect_tmpl_shape hc Shard2.code_elect_2
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom
        (show Regs.reg_elect_2_val ∈ ctlLive Shard2.pc_elect_2 from by decide +kernel))))
      (by decide)
  · exact elect_tmpl_shape hc Shard2.code_elect_3
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom
        (show Regs.reg_elect_3_val ∈ ctlLive Shard2.pc_elect_3 from by decide +kernel))))
      (by decide)
  · exact elect_tmpl_shape hc Shard3.code_elect_4
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom
        (show Regs.reg_elect_4_val ∈ ctlLive Shard3.pc_elect_4 from by decide +kernel))))
      (by decide)
  · exact elect_tmpl_shape hc Shard3.code_elect_5
      (readBits32_reg (holds_mem hat.2.2.2.2 (mem_factsFrom
        (show Regs.reg_elect_5_val ∈ ctlLive Shard3.pc_elect_5 from by decide +kernel))))
      (by decide)

/-- Warpgroup 0's vote either faults or names the full warp mask. -/
theorem w0_vote_tmpl (d : D) (hs : d.site = .vote) :
    ∀ t ins, (Control.sites P L g w).AtD d t → (Control.sites P L g w).inv d →
      kernel.code[(Control.sites P L g w).pc d]? =
      some ins → (∃ f, eventTmpl Assumptions.all L g t ins.op = .ub f) ∨
        ∃ a k, eventTmpl Assumptions.all L g t ins.op = .voteMode .any (2 ^ 32 - 1) a k ∧
          t.pc = 578 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  intro t ins hat _ hc
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_vote_0)
  have hm := readBits32_reg (L := L) (g := g)
    (holds_mem hat.2.2.2.2 (mem_factsFrom
      (show Regs.reg_vote_0_src1 ∈ ctlLive Shard1.pc_vote_0 from by decide +kernel)))
  have hmn : (truncBits 32 (Word.i32 (-1))).toNat = 2 ^ 32 - 1 := by decide +kernel
  change (∃ f, voteModeTmpl L g t .any 1 109 false (.reg 1112) = .ub f) ∨
    ∃ a k, voteModeTmpl L g t .any 1 109 false (.reg 1112) = .voteMode .any (2 ^ 32 - 1) a k ∧
      t.pc = 578
  simp only [voteModeTmpl, hm]
  cases hp : readPred L g t (.reg 109) with
  | error f => exact .inl ⟨f, rfl⟩
  | ok b =>
    simp only [hmn]
    split_ifs
    · exact .inr ⟨_, _, rfl, hat.1⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
end

end

section

-- domain: consistent
public section

/-! # The index warp's shuffle count

A state of the index warp has made `ixN` shuffles: the three of the startup and the head, two
per block done (`blockOf`, the arrivals on the four slots of `valid_coord_ready`), and those of
its own block before its site (`soff`: the first shuffle of a block is made at `sA1`/`sB1`, the
second at `sA2`/`sB2`, and from the coordinate store on both are). A step on an event of the
state's shape adds one exactly at a shuffle (`ixN_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The shuffles of the current block made before a site. -/
@[expose]
def soff : IxSite → Nat
  | .sA2 | .sB2 => 1
  | .stA | .bA | .arrA | .stB | .bB | .arrB => 2
  | _ => 0

/-- **The shuffles a state has made.** -/
@[expose]
def ixN (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Nat :=
  3 + 2 * blockOf L g n + soff d.site

@[simp] theorem soff_lenA : soff .lenA = 0 := rfl
@[simp] theorem soff_lenB : soff .lenB = 0 := rfl
@[simp] theorem soff_pre : soff .pre = 0 := rfl
@[simp] theorem soff_pf : soff .pf = 0 := rfl
@[simp] theorem soff_wA : soff .wA = 0 := rfl
@[simp] theorem soff_sA1 : soff .sA1 = 0 := rfl
@[simp] theorem soff_sA2 : soff .sA2 = 1 := rfl
@[simp] theorem soff_stA : soff .stA = 2 := rfl
@[simp] theorem soff_bA : soff .bA = 2 := rfl
@[simp] theorem soff_arrA : soff .arrA = 2 := rfl
@[simp] theorem soff_xpre : soff .xpre = 0 := rfl
@[simp] theorem soff_xpf : soff .xpf = 0 := rfl
@[simp] theorem soff_wB : soff .wB = 0 := rfl
@[simp] theorem soff_sB1 : soff .sB1 = 0 := rfl
@[simp] theorem soff_sB2 : soff .sB2 = 1 := rfl
@[simp] theorem soff_stB : soff .stB = 2 := rfl
@[simp] theorem soff_bB : soff .bB = 2 := rfl
@[simp] theorem soff_arrB : soff .arrB = 2 := rfl
@[simp] theorem soff_bar : soff .bar = 0 := rfl
@[simp] theorem soff_exit : soff .exit = 0 := rfl

theorem soff_of_incW {s : IxSite} (h : incW s = 0) : soff s = 0 := by
  cases s <;> simp_all [incW, soff]

theorem incW_ixNoMain (c : IxCtl) : incW (ixNoMain c).1 = 0 := by
  obtain ⟨-, -, h⟩ := zero_noMain c
  exact h

theorem incW_ixLens (c : IxCtl) : incW (ixLens c).1 = 0 := by
  unfold ixLens; dsimp only; split
  · exact incW_ixNoMain _
  · rfl

theorem incW_ixAfterA (P : Params) (c : IxCtl) : incW (ixAfterA P c).1 = 0 := by
  unfold ixAfterA; split
  · exact incW_ixLens c
  · rfl

theorem incW_mainEnd (c : IxCtl) : incW (mainEnd c).1 = 0 := by
  obtain ⟨-, -, h, -⟩ := keeps_mainEnd c
  exact h

theorem incW_xEnd (c : IxCtl) : incW (xEnd c).1 = 0 := by
  obtain ⟨-, -, h, -⟩ := keeps_xEnd c
  exact h

theorem incW_afterPre (P : Params) (L : Launch) (g : Nat) (c : IxCtl) :
    incW (afterPre P L g c).1 = 0 := by
  obtain ⟨-, -, h⟩ := zero_afterPre (P := P) (L := L) (g := g) c
  exact h

theorem incW_afterXpre (L : Launch) (g : Nat) (c : IxCtl) : incW (afterXpre L g c).1 = 0 := by
  obtain ⟨-, -, h, -⟩ := keeps_afterXpre (L := L) (g := g) c
  exact h

/-- **The block of the counts is the invariant's block**, at any poll state. -/
theorem blockOf_eq' {n : Cnt → Nat} {i w : Nat} (hc : RingCounts L g n i w) :
    blockOf L g n = i := by
  unfold blockOf
  rw [(hc 0).2, (hc 1).2, (hc 2).2, (hc 3).2]
  exact ring_sum i

/-- A class other than an arrival keeps the blocks. -/
theorem blockOf_ixQuiet {e : Event} (n : Cnt → Nat) (hq : ∀ l, kindOf e ≠ some (.arrive l)) :
    blockOf L g (V5.SiteMachine.bump cls n e) = blockOf L g n := by
  unfold blockOf
  rw [bump_eq (hq _), bump_eq (hq _), bump_eq (hq _), bump_eq (hq _)]

/-- An arrival on a slot's `coordReady` finishes a block. -/
theorem blockOf_ready {e : Event} {s : Fin 4} (n : Cnt → Nat) (hin : inRole e = true)
    (hk : kindOf e = some (.arrive (MbarRow.loc L g (.coordReady s)))) :
    blockOf L g (V5.SiteMachine.bump cls n e) = blockOf L g n + 1 := by
  have hb : ∀ t : Fin 4, V5.SiteMachine.bump cls n e (.arrive (MbarRow.loc L g (.coordReady t))) =
      n (.arrive (MbarRow.loc L g (.coordReady t))) + if t = s then 1 else 0 := by
    intro t
    by_cases hts : t = s
    · subst hts
      rw [bump_self hin hk]; simp
    · have hne : kindOf e ≠ some (.arrive (MbarRow.loc L g (.coordReady t))) := by
        rw [hk]; intro h
        simp only [Option.some.injEq, Cnt.arrive.injEq] at h
        exact hts (MbarFam.coordReady.inj (loc_inj h)).symm
      rw [bump_eq hne]; simp [hts]
  unfold blockOf
  rw [hb 0, hb 1, hb 2, hb 3]
  fin_cases s <;> simp <;> omega

/-- A step on a quiet event (no arrival) adds the shuffles of the site change. -/
theorem ixN_quiet {d d' : D} {n : Cnt → Nat} {e : Event}
    (hq : ∀ l, kindOf e ≠ some (.arrive l))
    (hs : soff d'.site = soff d.site + if Execution.isShfl e then 1 else 0) :
    ixN L g d' (V5.SiteMachine.bump cls n e) =
      ixN L g d n + if Execution.isShfl e then 1 else 0 := by
  unfold ixN
  rw [blockOf_ixQuiet n hq]
  omega

/-- **A step adds a shuffle exactly at a shuffle** (the sites `sA1`, `sA2`, `sB1`, `sB2`). -/
theorem ixN_step (hp : Pre P L m) {d d' : D} {n : Cnt → Nat} {e : Event}
    (hb : Body P L g d n) (hev : Ev P L g d e) (hnu : ∀ f, e.kind ≠ .ub f)
    (hs : succ P L g d e = some (some d')) :
    ixN L g d' (V5.SiteMachine.bump cls n e) =
      ixN L g d n + if Execution.isShfl e then 1 else 0 := by
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨hpc, hk⟩ := hev
  have hx : site ≠ .exit := by rintro rfl; simp [succ] at hs
  have hin : inRole e = true := by
    have := site_inRole site hx
    simp only [inRole, hpc, decide_eq_true_eq]; exact this
  obtain ⟨i, -, hsl, -, -, -⟩ := hb
  dsimp only at hsl
  obtain ⟨pc, kd⟩ := e
  dsimp only at hk hnu hs hin
  cases site with
  | exit => exact absurd rfl hx
  | lenA | lenB =>
    rcases hk with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
    · simp only [succ, lenNext] at hs
      obtain ⟨x, rfl⟩ := ncNext_some hs
      refine ixN_quiet (fun l => by simp [kindOf]) ?_
      first
        | rw [soff_of_incW (incW_ixAfterA P _)]
        | rw [soff_of_incW (incW_ixLens _)]
      simp [Execution.isShfl]
    · exact absurd rfl (hnu f)
  | pre | pf | xpre | xpf =>
    all_goals
      rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
      swap
      · exact absurd hk (hnu f)
      dsimp only at hk
      subst hk
      simp only [succ] at hs
      have e1 := fun c' => soff_of_incW (incW_afterPre P L g c')
      have e2 := fun c' => soff_of_incW (incW_afterXpre L g c')
      rcases pair_cases hs with h | ⟨y0, y1, h⟩ <;>
        refine ixN_quiet (fun l => by simp [kindOf]) ?_ <;>
        simp [Execution.isShfl, e1, e2, h]
  | wA | wB =>
    all_goals
      rcases hk with ⟨ok, rfl⟩ | ⟨f, rfl⟩
      swap
      · exact absurd rfl (hnu f)
      simp only [succ, poll, Option.some.injEq] at hs
      subst hs
      refine ixN_quiet (fun l => by cases ok <;> simp [kindOf]) ?_
      cases ok <;> simp [Execution.isShfl]
  | sA1 | sA2 | sB1 | sB2 =>
    all_goals
      rcases hk with ⟨a, b, c', r, ok, rfl⟩ | ⟨f, rfl⟩
      swap
      · exact absurd rfl (hnu f)
      simp only [succ] at hs
      obtain ⟨r', rfl⟩ := shflNext_some hs
      refine ixN_quiet (fun l => by simp [kindOf]) ?_
      simp [Execution.isShfl]
  | bA | bB =>
    all_goals
      rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
      swap
      · exact absurd rfl (hnu f)
      simp only [succ, Option.some.injEq] at hs
      subst hs
      refine ixN_quiet (fun l => by simp [kindOf]) ?_
      simp [Execution.isShfl]
  | stA =>
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    swap
    · exact absurd rfl (hnu f)
    simp only [succ, Option.some.injEq] at hs
    subst hs
    refine ixN_quiet (fun l => by simp [kindOf]) ?_
    have e1 : soff (afterSt L g .bA .arrA) = 2 := by
      rcases afterSt_cases (L := L) (g := g) .bA .arrA with e | e <;> rw [e] <;> rfl
    rcases stNext_cases (⟨.stA, el, ac, c⟩ : D) (ofC (afterSt L g .bA .arrA, c)) with h | h <;>
      simp [Execution.isShfl, h, e1]
  | stB =>
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    swap
    · exact absurd rfl (hnu f)
    simp only [succ, Option.some.injEq] at hs
    subst hs
    refine ixN_quiet (fun l => by simp [kindOf]) ?_
    have e1 : soff (afterSt L g .bB .arrB) = 2 := by
      rcases afterSt_cases (L := L) (g := g) .bB .arrB with e | e <;> rw [e] <;> rfl
    rcases stNext_cases (⟨.stB, el, ac, c⟩ : D) (ofC (afterSt L g .bB .arrB, c)) with h | h <;>
      simp [Execution.isShfl, h, e1]
  | bar =>
    simp only [EvK] at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    refine ixN_quiet (fun l => by simp [kindOf]) ?_
    simp [Execution.isShfl]
  | arrA | arrB =>
    all_goals
      simp only [EvK] at hk
      subst hk
      simp only [succ, Option.some.injEq] at hs
      subst hs
      have hr : kindOf ⟨pc, .arrive (smLoc L g (readyW L c) 0) 0 1 true .cta⟩ =
          some (.arrive (MbarRow.loc L g (.coordReady (MbarRow.slot4 i)))) := by
        simp only [kindOf, ready_loc hp, hsl]
      unfold ixN
      rw [blockOf_ready n hin hr]
    first
      | (have e := soff_of_incW (incW_mainEnd c); simp [Execution.isShfl, e]; omega)
      | (have e := soff_of_incW (incW_xEnd c); simp [Execution.isShfl, e]; omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

-- domain: consistent
public section

/-! # The words an index lane keeps are its shuffles' receives

`ix_rv`: at every state of an index lane before undefined behaviour, the words `rv1` and `rv2`
the machine keeps (past the first and the second shuffle of the block) are the received words of
the lane's shuffles number `N - soff` and `N - 1` (counting from 0), `N` the shuffles the lane
has made. `RecvAt X g c v`: the lane's shuffle with `c` shuffles before it received `v`. -/

/-! # The words an index state keeps are the shuffles it received

A state of the index warp past its block's first shuffle (`soff d.site ≥ 1`) keeps the word that
shuffle received in `rv1`, and past the second (`soff = 2`) the second's in `rv2`. With `N` the
shuffles the lane has made, they are the receives number `N - soff` and `N - 1` (counting from
0): `RvInv R N d` for a relation `R` of a count and a received word. `rv_step`: a step of the
machine on an event keeps it, given that the event's received word, if it is a shuffle's, is
related to the count `N`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **The receive invariant**: the words the state keeps are receives number `N - soff` and
`N - 1`. -/
@[expose]
def RvInv (R : Nat → Value → Prop) (N : Nat) (d : D) : Prop :=
  (1 ≤ soff d.site → R (N - soff d.site) d.c.rv1) ∧ (soff d.site = 2 → R (N - 1) d.c.rv2)

theorem rvInv_zero {R : Nat → Value → Prop} {N : Nat} {d : D} (h : soff d.site = 0) :
    RvInv R N d := ⟨fun h1 => by omega, fun h2 => by omega⟩

theorem soff_vac {s : IxSite} (h : Vac s) : soff s = 0 := by
  cases s <;> simp only [Vac] at h <;> rfl

theorem rvInv_of {R : Nat → Value → Prop} {N : Nat} {d d' : D} (hs : soff d'.site = soff d.site)
    (hc : d'.c = d.c) (h : RvInv R N d) : RvInv R N d' := by
  unfold RvInv at h ⊢
  rw [hs, hc]
  exact h

theorem shflNext_ev {e : Event} {f : Value → D} {a : D} (h : shflNext e f = some (some a)) :
    ∃ md av b c r ok, e.kind = .shfl md av b c r ok ∧ a = f r := by
  unfold shflNext at h
  split at h
  · rename_i md av b c r ok hk
    exact ⟨md, av, b, c, r, ok, hk, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

/-- **A step keeps the receive invariant.** -/
theorem rv_step {R : Nat → Value → Prop} {N : Nat} {d a : D} {e : Event}
    (hI : RvInv R N d) (hev : Ev P L g d e)     (hs : succ P L g d e = some (some a))
    (hf : ∀ md av b c r ok, e.kind = .shfl md av b c r ok → R N r) :
    RvInv R (N + if Execution.isShfl e then 1 else 0) a := by
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  dsimp only at hk hs hI hf
  cases site with
  | exit => simp [succ] at hs
  | lenA | lenB =>
    simp only [succ] at hs
    obtain ⟨x, rfl⟩ := lenNext_some hs
    first
      | exact rvInv_zero (soff_of_incW (incW_ixAfterA P _))
      | exact rvInv_zero (soff_of_incW (incW_ixLens _))
  | pre | pf | xpre | xpf =>
    all_goals
      simp only [succ] at hs
      have e1 := fun c' => soff_of_incW (incW_afterPre P L g c')
      have e2 := fun c' => soff_of_incW (incW_afterXpre L g c')
      refine rvInv_zero ?_
      rcases pair_cases hs with ⟨h1, -⟩ | ⟨y0, y1, h⟩
      · simp [h1, soff]
      · simp [h, e1, e2]
  | wA | wB =>
    all_goals
      simp only [succ] at hs
      refine rvInv_zero ?_
      rcases poll_cases hs with rfl | rfl <;> rfl
  | sA1 | sA2 | sB1 | sB2 =>
    all_goals
      simp only [succ] at hs
      obtain ⟨md, av, b, c', r, ok, hk', rfl⟩ := shflNext_ev hs
      dsimp only at hk'
      subst hk'
      have hr := hf md av b c' r ok rfl
      simp only [Execution.isShfl, ite_true]
      first
        | exact ⟨fun _ => by simpa [soff] using hr, fun h => by simp [soff] at h⟩
        | exact ⟨fun _ => by simpa [soff] using hI.1 (by simp [soff]),
            fun _ => by simpa [soff] using hr⟩
  | bA | bB =>
    all_goals
      simp only [succ, Option.some.injEq] at hs
      subst hs
      rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩ <;>
        simp only [Execution.isShfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
        exact rvInv_of (by simp [soff]) rfl hI
  | stA =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    have hn : (if Execution.isShfl ⟨pc, kd⟩ then 1 else 0) = 0 := by
      rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩ <;> simp [Execution.isShfl]
    rw [hn, Nat.add_zero]
    rcases stNext_cases (⟨.stA, el, ac, c⟩ : D) (ofC (afterSt L g .bA .arrA, c)) with
      ⟨h1, h2⟩ | h
    · exact rvInv_of (d := ⟨.stA, el, ac, c⟩) (by rw [h1]) h2 hI
    · rw [h]
      rcases afterSt_cases (L := L) (g := g) .bA .arrA with e | e <;> rw [e] <;>
        exact rvInv_of (d := ⟨.stA, el, ac, c⟩) (by simp [soff]) rfl hI
  | stB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    have hn : (if Execution.isShfl ⟨pc, kd⟩ then 1 else 0) = 0 := by
      rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩ <;> simp [Execution.isShfl]
    rw [hn, Nat.add_zero]
    rcases stNext_cases (⟨.stB, el, ac, c⟩ : D) (ofC (afterSt L g .bB .arrB, c)) with
      ⟨h1, h2⟩ | h
    · exact rvInv_of (d := ⟨.stB, el, ac, c⟩) (by rw [h1]) h2 hI
    · rw [h]
      rcases afterSt_cases (L := L) (g := g) .bB .arrB with e | e <;> rw [e] <;>
        exact rvInv_of (d := ⟨.stB, el, ac, c⟩) (by simp [soff]) rfl hI
  | bar =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact rvInv_zero rfl
  | arrA =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact rvInv_zero (soff_of_incW (incW_mainEnd c))
  | arrB =>
    simp only [succ, Option.some.injEq] at hs
    subst hs
    exact rvInv_zero (soff_of_incW (incW_xEnd c))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The receive of a shuffle**: the lane's shuffle with `c` shuffles before it received `v`. -/
@[expose]
def RecvAt (X : Execution) (g c : Nat) (v : Value) : Prop :=
  ∃ j pc md a b cc ok, X.get (g, j) = some ⟨pc, .shfl md a b cc v ok⟩ ∧
    ((X.tr g).take j).countP Execution.isShfl = c

/-- **The words an index lane's state keeps are its receives.** -/
theorem ix_rv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) :
    ∀ {k : Nat} {d : Index.D} {n : Cls → Nat}, NoUbBefore X g k →
      threadStateAt P L X g k = some (some (idxState P L g d n)) →
      RvInv (RecvAt X g) (((X.tr g).take k).countP Execution.isShfl) d := by
  intro k
  induction k with
  | zero =>
    intro d n _ h
    rw [threadState_zero] at h
    have h1 := congrArg Prod.fst (Option.some.inj (Option.some.inj h))
    exact (enter_top_ne_index (s := (startupCode P L g).init) h1).elim
  | succ k ih =>
    intro d n hub h
    cases hg : (X.tr g)[k]? with
    | none =>
      have hl : (X.tr g).length ≤ k := List.getElem?_eq_none_iff.mp hg
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at h
      have := ih (hub.mono (by omega)) h
      rw [List.take_of_length_le hl] at this
      rw [List.take_of_length_le (by omega)]
      exact this
    | some f =>
      rw [threadState_succ (P := P) (L := L) hg] at h
      have hget : X.get (g, k) = some f := hg
      have hfub := hub.ne (by omega) hget
      cases hs : threadStateAt P L X g k with
      | none => simp [hs] at h
      | some o =>
        rw [hs] at h
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at h
        | some σ0 =>
          rcases next_into_index h rfl with ⟨d0, n0, rfl⟩ | ⟨n0, rfl⟩
          · obtain ⟨d3, n', hsucc, heq⟩ := thread_next_index h
            obtain ⟨rfl, -⟩ : d = d3 ∧ n = n' := by
              simp only [idxState, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
                true_and] at heq
              exact ⟨heq.1, heq.2⟩
            have hI := ih (hub.mono (by omega)) hs
            obtain ⟨hev, -, -⟩ := ix_evAt hp hX hFw hget hfub hs
            have hcnt : ((X.tr g).take (k + 1)).countP Execution.isShfl =
                ((X.tr g).take k).countP Execution.isShfl +
                  if Execution.isShfl f then 1 else 0 := by
              rw [List.take_add_one, hg, List.countP_append]
              simp
            rw [hcnt]
            refine rv_step hI hev hsucc fun md av b c r ok hk => ?_
            obtain ⟨pc, kd⟩ := f
            simp only at hk
            subst hk
            exact ⟨k, pc, md, av, b, c, ok, hget, rfl⟩
          · obtain rfl := thread_next_hsh_idx h rfl
            exact rvInv_zero (soff_vac (vac_ixFirst P L g))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The startup's collectives in the pc count

At a startup state the count `ncT` is the startup's own `ncS` (`startup_nc`), and a startup step
keeps it (`startup_nc_step`), also the step that leaves the startup into the warpgroup of the
launch (`ncW_entry`: the entry's first pc is past no collective the barrier's was not). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The pc of a startup state is its site's. -/
theorem pc_startup (d : Startup.D) (n : Cls → Nat) :
    (thread P L x).pc (.inl d, n) = d.site.pc := rfl

/-- **At a startup state the pc count is the startup's.** -/
theorem startup_nc (hp : Pre P L m) {d : Startup.D} {n : Cls → Nat}
    (hW : Startup.RefW L x d (n .shfl)) (hx : Startup.exitOf d = none) :
    ncT P L x (.inl d, n) = Startup.ncS d := by
  have hw := Startup.warpW_ne (g := x) hp
  obtain ⟨site, x1, x2⟩ := d
  unfold ncT
  rw [pc_startup]
  cases site with
  | sh j => fin_cases j <;> simp [Startup.ncS, Startup.Site.pc, ncW_six, ncW_nine]
  | enter q => simp [Startup.exitOf] at hx
  | bar =>
    obtain ⟨-, -, h2⟩ := hW
    simp only at h2
    simp only [Startup.ncS, Startup.notWarp0, Startup.Site.pc, h2, hw, ncW_ninetyseven]
    by_cases h0 : warpOf L x = 0 <;> simp [h0]
  | elect j =>
    obtain ⟨-, -, -, h0⟩ := hW
    rw [h0]
    fin_cases j <;> simp [Startup.ncS, Startup.Site.pc] <;> decide
  | init n =>
    obtain ⟨-, -, h2, h0⟩ := hW
    have hn0 : Startup.notWarp0 x2 = false := by
      simp only at h2; simp [Startup.notWarp0, h2, hw, h0]
    rw [Startup.ncS_other (d := ⟨.init n, x1, x2⟩) (by simp) (by simp)]
    simp only [hn0, Bool.false_eq_true, ite_false, Startup.Site.pc, h0]
    refine ncW_zero_mid ?_ ?_ <;> (fin_cases n <;> decide)
  | _ =>
    all_goals
      obtain ⟨-, -, h2, h0⟩ := hW
      have hn0 : Startup.notWarp0 x2 = false := by
        simp only at h2; simp [Startup.notWarp0, h2, hw, h0]
      rw [Startup.ncS_other (by simp) (by simp)]
      simp only [hn0, Bool.false_eq_true, ite_false, Startup.Site.pc, h0]
      apply ncW_zero_mid <;> decide

theorem frag_init_pc (i : Entry) :
    (frag P L x i).pc (frag P L x i).init = Entry.pc i := by
  cases i <;> rfl

theorem entry_pc_eq (hp : Pre P L m) :
    Entry.pc (entryOfWg L x) = if warpOf L x < 4 then 103 else if warpOf L x < 8 then 1842
      else 2606 := by
  have h3 := wgOf_lt (g := x) hp
  have hw : warpOf L x / 4 = wgOf L x := by simp only [wgOf, warpOf]; omega
  rcases (by omega : wgOf L x = 0 ∨ wgOf L x = 1 ∨ wgOf L x = 2) with h | h | h
  · simp [entryOfWg, h, Entry.pc]
    split_ifs <;> omega
  · simp [entryOfWg, h, Entry.pc]
    split_ifs <;> omega
  · simp [entryOfWg, h, Entry.pc]
    split_ifs <;> omega

/-- The state after a step from a startup state that leaves it is at its warpgroup's entry. -/
theorem enter_pc (hp : Pre P L m) {d d' : Startup.D} {n n' : Cls → Nat}
    (hW : Startup.RefW L x d (n .shfl)) (hb : d.site = .bar) (hd : d' = Startup.enterOf d) :
    (thread P L x).pc (enterTable (startupCode P L x) (threadPartTable P L x)
      (selectRole (startupEnter P L x) (sel P L x)) d', n') = Entry.pc (entryOfWg L x) := by
  obtain ⟨site, x1, x2⟩ := d
  simp only at hb
  subst hb
  obtain ⟨-, h1, h2⟩ := hW
  simp only at h1 h2
  have hx1 : (Startup.enterOf (⟨.bar, x1, x2⟩ : Startup.D)).x1 = x1 := by
    unfold Startup.enterOf; split_ifs <;> rfl
  have hx2 := Startup.enterOf_x2 (⟨.bar, x1, x2⟩ : Startup.D)
  have hent := enter_wg (P := P) (L := L) (g := x) hp (d := ⟨.bar, x1, x2⟩) h1
  subst hd
  have hsel : sel P L x (entryOfWg L x) (Startup.enterOf (⟨.bar, x1, x2⟩ : Startup.D)) =
      some (entryOfWg L x) := by
    unfold sel
    split_ifs with hh
    · rfl
    · exact absurd ⟨by rw [hx1, h1], by rw [hx2]; exact h2⟩ hh
  simp only [V5.SiteMachine.enter, selectRole, hent, Option.map_some, hsel]
  generalize entryOfWg L x = i
  cases i <;> rfl

/-- **A startup step keeps the pc count**, also the one into the warpgroup. -/
theorem startup_nc_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) {k : Nat}
    {d : Startup.D} {n : Cls → Nat} {e : Event} {σ' : (thread P L x).D}
    (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some (.inl d, n)))
    (hn : (thread P L x).next (.inl d, n) e = some (some σ')) :
    ncT P L x σ' = ncT P L x (.inl d, n) +
      if (thread P L x).pc (.inl d, n) ∈ collPcs then 1 else 0 := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  obtain ⟨σ0, hσ0, hJ, hi, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  have hxd : Startup.exitOf d = none := by simpa [selectRole, startupEnter] using hi.2
  obtain ⟨-, hW, -⟩ := id hJ
  have hpc := thread_event_pc hp hX he hσ hne
  have hc := coll_iff_pc hX he hne
  rw [next_startup] at hn
  cases hs : Startup.succ L x d e with
  | none => rw [hs] at hn; cases hn
  | some o =>
    cases o with
    | none => rw [hs] at hn; cases hn
    | some d' =>
      rw [hs] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      have hst := Startup.ncS_step hev hne (fun j hj => startup_warp0 hJ hj) hs
      have hcol : (if V5.Progress.isWarpColl e = true then 1 else 0) =
          if (thread P L x).pc (.inl d, n) ∈ collPcs then 1 else 0 := by
        by_cases h : V5.Progress.isWarpColl e = true
        · simp [h, hpc ▸ hc.mp h]
        · have : (thread P L x).pc (.inl d, n) ∉ collPcs := fun h' => h (hc.mpr (hpc ▸ h'))
          simp [h, this]
      by_cases hx' : Startup.exitOf d' = none
      · rw [← hcol, startup_nc hp hW hxd, ← hst]
        have hg : selectRole (startupEnter P L x) (sel P L x) d' = none :=
          selectRole_none.mpr (by simpa [startupEnter] using hx')
        simp only [V5.SiteMachine.enter, hg]
        have hst1 : threadStateAt P L X x (k + 1) =
            some (some (.inl d', V5.SiteMachine.bump cls n e)) := by
          rw [threadState_succ (P := P) (L := L) (show (X.tr x)[k]? = some e from he), hσ]
          show (thread P L x).next _ e = _
          rw [next_startup, hs]
          simp [V5.SiteMachine.enter, hg]
        have hJ' := (follow_iff.mp hFw x hx (k + 1)).2 _ hst1
        obtain ⟨-, hW', -⟩ := hJ'
        exact startup_nc hp hW' hx'
      · obtain ⟨hb, hd'⟩ := succ_enter hs hx'
        have h97 : (thread P L x).pc (.inl d, n) = 97 := by rw [pc_startup, hb]; rfl
        have hno : (97 : Nat) ∉ collPcs := by decide
        unfold ncT
        rw [enter_pc hp hW hb hd', entry_pc_eq hp, h97]
        simp only [hno, ite_false, Nat.add_zero]
        exact (ncW_entry _ (warpOf_lt hp)).symm

theorem entryPc_notColl (r : Entry) : Entry.pc r ∉ collPcs := by
  cases r <;> decide

/-- **After a blocking event of the startup** the machine runs on, at no collective. -/
theorem startup_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) {k : Nat}
    {d : Startup.D} {n : Cls → Nat} {e : Event}
    (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some (.inl d, n)))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next (.inl d, n) e ≠ none ∧ ∀ σ', (thread P L x).next (.inl d, n) e =
      some (some σ') → (thread P L x).pc σ' ∉ collPcs := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  obtain ⟨σ0, hσ0, hJ, hi, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  obtain ⟨-, hW, -⟩ := id hJ
  obtain ⟨site, x1, x2⟩ := d
  have hev' : Startup.Ev L x ⟨site, x1, x2⟩ e := hev
  have hgate : ∀ d' : Startup.D, Startup.exitOf d' = none → enterTable (startupCode P L x)
      (threadPartTable P L x) (selectRole (startupEnter P L x) (sel P L x)) d'
        = .inl d' := fun d' hx' => by
    have hg : selectRole (startupEnter P L x) (sel P L x) d' = none :=
      selectRole_none.mpr (by simpa [startupEnter] using hx')
    simp only [V5.SiteMachine.enter, hg]
  cases site with
  | alloc =>
    refine ⟨by rw [next_startup]; simp [Startup.succ], fun σ' hσ' => ?_⟩
    rw [next_startup] at hσ'
    simp only [Startup.succ] at hσ'
    split_ifs at hσ' <;>
      (simp only [Option.map_some, Option.some.injEq] at hσ'; subst hσ';
       rw [hgate _ (by simp [Startup.exitOf])]; simp only [Startup.Site.pc]; decide)
  | relinq =>
    refine ⟨by rw [next_startup]; simp [Startup.succ], fun σ' hσ' => ?_⟩
    rw [next_startup] at hσ'
    simp only [Startup.succ, Option.map_some, Option.some.injEq] at hσ'
    subst hσ'
    rw [hgate _ (by simp [Startup.exitOf])]; simp only [Startup.Site.pc]; decide
  | bar =>
    refine ⟨by rw [next_startup]; simp [Startup.succ], fun σ' hσ' => ?_⟩
    rw [next_startup] at hσ'
    simp only [Startup.succ, Option.map_some, Option.some.injEq] at hσ'
    subst hσ'
    rw [enter_pc hp hW rfl rfl]
    exact entryPc_notColl _
  | sh j =>
    exfalso
    fin_cases j <;> (obtain ⟨r, ok, hk⟩ := hev'; rw [hk] at hb; simp [V5.Progress.Unblocking] at hb)
  | elect j =>
    exfalso
    obtain ⟨inst, ld, -, hk⟩ := hev'
    rw [hk] at hb; simp [V5.Progress.Unblocking] at hb
  | init n => exfalso; rw [hev'] at hb; simp [V5.Progress.Unblocking] at hb
  | fence => exfalso; rw [hev'] at hb; simp [V5.Progress.Unblocking] at hb
  | allocSt =>
    exfalso
    obtain ⟨col, -, hk⟩ := hev'
    rw [hk] at hb; simp [V5.Progress.Unblocking] at hb
  | ld =>
    exfalso
    rcases hev' with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
      simp [V5.Progress.Unblocking] at hb
  | trap => exfalso; rw [hev'] at hb; simp [V5.Progress.Unblocking] at hb
  | enter q =>
    exfalso
    have := hi.2
    simp [selectRole, startupEnter, Startup.exitOf] at this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 2's length words are the launch's
-- domain: consistent

A warpgroup-2 state records the two length words it loaded (`l0`, `l1`). From the Q poll on they
are the launch's words of the CTA's row (`deq_words`: `lenWA`, `lenWB`, `Lib/Rounds.lean`), so the
role's block count is the CTA's (`deq_rounds`: `Dequant.rounds d.l0 d.l1 = blocksOf`). The words
are set by the set-up (the parameters; the CTA is inside the batch, `batch_in`) and by the two
`.nc` length loads, which read the row's words in a consistent execution (`deq_topk`,
`deq_extra`, `Dequant/Nc.lean`); every other step keeps them (`keep_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Dequant.Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A set-up site of warpgroup 2 (before the Q poll). -/
@[expose]
def deqSetup : Dequant.Site → Bool
  | .smr | .lenA | .lenB => true
  | _ => false

/-- **The words a warpgroup-2 state has recorded.** -/
@[expose]
def deqWordsOk (P : Params) (L : Launch) (g : Nat) (d : Dequant.Control.D) : Prop :=
  match d.site with
  | .smr => True
  | .lenA => eqz64 (pw8 (P.topkLenBase.getD 0)) = false ∧ d.l1 = pw P.extra_topk
  | .lenB => eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false ∧ d.l0 = lenWA P L (g / L.block)
  | _ => d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block)

private theorem rawNext_set (r : Fin 4) (s : Fin 8) : deqSetup (rawNext r s) = false := by
  revert r s; decide
private theorem storeNext_set (r : Fin 4) (s : Fin 8) : deqSetup (storeNext r s) = false := by
  revert r s; decide
/-- **A step after the set-up keeps the words** and stays after the set-up. -/
theorem keep_step {d a : Dequant.Control.D} {f : Event} (hs : deqSetup d.site = false)
    (h : succ P L g d f = some (some a)) :
    a.l0 = d.l0 ∧ a.l1 = d.l1 ∧ deqSetup a.site = false := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hw {s' : Dequant.Site} (h' : deqSetup s' = false) :
      ∀ {a : Dequant.Control.D}, some (some a) =
        some (some (⟨s', el, ac, l0, l1, cnt, sb, pb⟩ : Dequant.Control.D)) →
      a.l0 = l0 ∧ a.l1 = l1 ∧ deqSetup a.site = false := by
    intro a h; cases h; exact ⟨rfl, rfl, h'⟩
  cases site with
  | smr | lenA | lenB => simp [deqSetup] at hs
  | exit => simp [succ] at h
  | wq =>
    simp only [succ] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · simp only [loopEntry]; split <;> simp [deqSetup]
      · exact ⟨rfl, rfl, hs⟩
    · cases h
  | wraw | wsv =>
    simp only [succ, poll] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split <;> simp [deqSetup]
    · cases h
  | scale r =>
    simp only [succ] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [scaleNext]; split <;> simp [deqSetup]
    · cases h
  | raw r s =>
    simp only [succ, dataRd] at h
    split at h
    · exact hw (rawNext_set r s) h.symm
    · cases h
  | store r s => exact hw (storeNext_set r s) h.symm
  | fpx | arrD | bar => exact hw rfl h.symm
  | arrF =>
    simp only [succ, advance, Option.some.injEq] at h
    subst h
    split <;> simp [deqSetup]

/-- After the set-up the words are the launch's. -/
theorem words_of_ok {d : Dequant.Control.D} (hs : deqSetup d.site = false)
    (h : deqWordsOk P L g d) :
    d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block) := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | smr | lenA | lenB => simp [deqSetup] at hs
  | _ => exact h

/-- Launch words after the set-up are recorded words. -/
theorem ok_of_words {d : Dequant.Control.D} (hs : deqSetup d.site = false)
    (h0 : d.l0 = lenWA P L (g / L.block)) (h1 : d.l1 = lenWB P L (g / L.block)) :
    deqWordsOk P L g d := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | smr | lenA | lenB => simp [deqSetup] at hs
  | _ => exact ⟨h0, h1⟩

/-- **A set-up step records the launch's words**, given the length loads' words. -/
theorem setup_step (hp : Pre P L m) {d a : Dequant.Control.D} {f : Event}
    (hok : deqWordsOk P L g d)
    (hA : d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false →
      succ P L g d f = some (some (afterA P { d with l0 := W (P.topkLen (ctaidY L g)) })))
    (hB : d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false →
      succ P L g d f = some (some { d with site := .wq, l1 := W (P.extraTopkLen (ctaidY L g)) }))
    (h : succ P L g d f = some (some a)) : deqWordsOk P L g a := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | smr =>
    simp only [succ, afterSmr, batch_in hp g, Option.some.injEq] at h
    subst h
    cases hA0 : eqz64 (pw8 (P.topkLenBase.getD 0)) <;>
      cases hB0 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) <;>
      simp only [hA0, hB0, afterA, deqWordsOk, lenWA, lenWB, ite_true, ite_false,
        Bool.false_eq_true, and_self]
  | lenA =>
    obtain ⟨hA1, hl1⟩ := hok
    rw [hA rfl hA1, Option.some.injEq, Option.some.injEq] at h
    subst h
    cases hB0 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) <;>
      simp only [hB0, afterA, deqWordsOk, lenWA, lenWB, hA1, hl1, rowOf_cta, ite_true, ite_false,
        Bool.false_eq_true, and_self]
  | lenB =>
    obtain ⟨hB1, hl0⟩ := hok
    rw [hB rfl hB1, Option.some.injEq, Option.some.injEq] at h
    subst h
    exact ⟨hl0, by simp [lenWB, hB1, rowOf_cta]⟩
  | _ =>
    obtain ⟨h1, h2, h3⟩ := keep_step (by rfl) h
    obtain ⟨w0, w1⟩ := words_of_ok (by rfl) hok
    exact ok_of_words h3 (h1.trans w0) (h2.trans w1)

/-- The warpgroup-2 states with their recorded words. -/
@[expose]
def DeqWordsR (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  ∀ d n, σ = (.inr ⟨.inl .dequant, d⟩, n) → deqWordsOk P L g d

/-- A state the glue enters is a role's first state. -/
private theorem enter_ok {s : (startupCode P L g).D} {d : Dequant.Control.D} {n n' : Cls → Nat}
    (h : (enterTable (startupCode P L g) (threadPartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) s, n) =
      (.inr ⟨.inl .dequant, d⟩, n')) : deqWordsOk P L g d := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨h1, -⟩ := h
    rename_i i _
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h1
      obtain ⟨-, h2⟩ := h1
      cases eq_of_heq h2
      trivial
    | inr r => simp at h1
  · simp at h

/-- **The thread state behind a warpgroup-2 event.** -/
theorem deq_fired (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Dequant.Control.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .dequant, d⟩, n))) :
    let deq := Dequant.Control.sites P L g (warpW L g)
    ∃ t ins o, deq.AtD d t ∧ deq.inv d ∧ kernel.code[deq.pc d]? = some ins ∧
      Fires (deq.pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hub
  exact ⟨t, ins, o, hat, hi, hc, hf⟩

/-- A warpgroup-2 step from a state with its words, in a consistent execution. -/
private theorem deq_step_ok (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d d' : Dequant.Control.D} {n : Cls → Nat} {i : Nat} {f : Event}
    (hσ : threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d⟩, n)))
    (hf : (X.tr g)[i]? = some f) (hok : deqWordsOk P L g d)
    (ha : succ P L g d f = some (some d')) : deqWordsOk P L g d' := by
  have hget : X.get (g, i) = some f := hf
  have nc {s : Dequant.Site} (hs : d.site = s) (hs' : s = .lenA ∨ s = .lenB) :
      ∀ fl, f.kind ≠ .ub fl := by
    intro fl hk
    rcases hs' with rfl | rfl <;> simp [succ, hs, hk] at ha
  refine setup_step hp hok (fun hs hA => ?_) (fun hs hB => ?_) ha
  · obtain ⟨t, ins, o, hat, hi, hc, hf'⟩ := deq_fired hp hX hget (nc hs (.inl rfl)) hσ
    exact deq_topk hp hX hget hat hi hc hf' hA hs
  · obtain ⟨t, ins, o, hat, hi, hc, hf'⟩ := deq_fired hp hX hget (nc hs (.inr rfl)) hσ
    exact deq_extra hp hX hget hat hi hc hf' hB hs

/-- **Warpgroup 2's states carry the launch's words** (`deqWordsOk`). -/
theorem deq_words (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) : DeqWordsR P L g σ := by
  refine region_stays_ev (DeqWordsR P L g) (j := 0) ?_ (threadState_zero ..) ?_ k
    (Nat.zero_le k) σ hσ
  · rintro i ⟨s | ⟨r, d⟩, n⟩ σ' f - hσi hR hf hn d' n' rfl
    · change (thread P L g).next (Sum.inl s, n) f = _ at hn
      rw [next_startup] at hn
      cases hs : Startup.succ L g s f with
      | none => simp [hs] at hn
      | some o =>
        cases o with
        | none => simp [hs] at hn
        | some s' =>
          simp only [hs, Option.map_some, Option.some.injEq] at hn
          exact enter_ok hn
    · rw [thread_next_part] at hn
      rcases hs : (threadParts P L g r).next d f with _ | _ | a
      · rw [hs] at hn
        cases hn
      · rw [hs] at hn
        cases hn
      rw [hs] at hn
      have hpart := Sum.inr.inj (congrArg Prod.fst (Option.some.inj (Option.some.inj hn)))
      have hr : r = .inl .dequant := congrArg Sigma.fst hpart
      subst r
      obtain ⟨-, hdata⟩ := Sigma.mk.inj_iff.mp hpart
      cases eq_of_heq hdata
      exact deq_step_ok hp hX hσi hf (hR d n rfl) hs
  · rintro d n h
    exact enter_ok (s := (startupCode P L g).init) (n := fun _ => 0) h

/-- Away from the length loads warpgroup 2's machine never stops. -/
private theorem succ_ne_none {d : Dequant.Control.D} {e : Event} (hA : d.site ≠ .lenA)
    (hB : d.site ≠ .lenB) : succ P L g d e ≠ some none := by
  intro h
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | lenA => exact hA rfl
  | lenB => exact hB rfl
  | wq | scale _ => simp only [succ] at h; split at h <;> simp at h
  | wraw | wsv => simp only [succ, poll] at h; split at h <;> simp at h
  | raw _ _ => simp only [succ, dataRd] at h; split at h <;> simp at h
  | _ => simp [succ] at h

/-- **Warpgroup 2's machine does not stop at its events** (the no-stop obligation of
`Common/FollowProof.lean`): its length loads read the launch's 32-bit words. -/
theorem deq_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Dequant.Control.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .dequant, d⟩, n))) :
    succ P L g d e ≠ some none := by
  have hok := deq_words hp hX hσ d n rfl
  have nc {s : Dequant.Site} (hs : d.site = s) (hs' : s = .lenA ∨ s = .lenB)
      (hu : ∃ fl, e.kind = .ub fl) : succ P L g d e ≠ some none := by
    obtain ⟨fl, hk⟩ := hu
    rcases hs' with rfl | rfl <;> simp [succ, hs, hk]
  by_cases hA : d.site = .lenA
  · by_cases hu : ∃ fl, e.kind = .ub fl
    · exact nc hA (.inl rfl) hu
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := deq_fired hp hX he (fun fl h => hu ⟨fl, h⟩) hσ
    have hok' := hok
    simp only [deqWordsOk, hA] at hok'
    rw [deq_topk hp hX he hat hi hc hf hok'.1 hA]
    simp
  by_cases hB : d.site = .lenB
  · by_cases hu : ∃ fl, e.kind = .ub fl
    · exact nc hB (.inr rfl) hu
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := deq_fired hp hX he (fun fl h => hu ⟨fl, h⟩) hσ
    have hok' := hok
    simp only [deqWordsOk, hB] at hok'
    rw [deq_extra hp hX he hat hi hc hf hok'.1 hB]
    simp
  exact succ_ne_none hA hB

/-- **Warpgroup 2's block count is the CTA's**: after the set-up, the blocks of the recorded
words are `blocksOf P L (g / L.block)`. -/
theorem deq_rounds (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : Dequant.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .dequant, d⟩, n)))
    (hs : deqSetup d.site = false) :
    Dequant.rounds d.l0 d.l1 = blocksOf P L (g / L.block) := by
  obtain ⟨h0, h1⟩ := words_of_ok hs (deq_words hp hX hσ d n rfl)
  rw [h0, h1]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
