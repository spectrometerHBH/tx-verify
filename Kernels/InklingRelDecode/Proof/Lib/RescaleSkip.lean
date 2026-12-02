-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Poll
public import Lemmas.V5.Progress.Warp
public import Lemmas.Hw.Tmem.Tmem1ReadyG
public import Lemmas.Hw.Step.TmemPair
public import Lemmas.V5.Kernel.Next
public import Lemmas.Hw.Step.TensorDrainInOrder
import Lemmas.Hw.Step.CtaBarNamed
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Lemmas.Protocol.NamedBarArrive
import Lemmas.Hw.CtaBarrier.CtaBarrierIdentity
import Lemmas.Hw.Step.WarpLanes
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Protocol.SingleTmaRing.Order
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Cert.SymExec
public import Core.Tc.TcMmaCollector
public import Lemmas.V5.Domain.Trace
public import Core.Tc.TcMmaValue
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.UnitsTrace
public import Lemmas.Hw.Tcgen05.TcMmaF16Sum
import Lemmas.V5.Cert.StaticTc
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lemmas.V5.Domain.Ops
import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.V5.Core.Exec
public import Lemmas.Hw.Register.RegisterFrame

/-! ## Lib.Progress5 -/

section

public section

/-! # The progress facts of the kernel's schedule over V5 site machines

The facts of `Lemmas/Kernel/Progress/{NextEv,WarpCollPair,WarpCls}.lean` and of the quiet
asynchronous steps (`Lemmas/Quiet/Progress/{Async,AsyncCp,TmemOne}.lean`) that the kernel uses,
over a V5 time table (`V5.Progress.Timed`) for the epilogue machine.

* `NextEv`, `timeAt`: a lane's next event and its time after `k` events; `WaitBlk`, `LagN`: the
  blocker shape of a channel at a wait and the hand-off schedule that gives it.
* `CollPos`, `WarpPair`, `collAt`, `WarpCls`, `warpPair_of_cls`: the warp collectives of two
  lanes of a warp, from a classification of their states.
* `tensor_stepsV`, `commit_stepsV`, `tmem_one_stepsV`: the asynchronous obligations step. -/

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX PTX.V5.Progress MBarrier

noncomputable section

variable {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {M : Timed mode K A L} {X Y : Execution} {g : Nat}

/-! ### Next events and times -/

/-- **The next event of lane `g`**: a consistent execution extends `g`'s trace by `e`. -/
@[expose] def NextEv (L : Launch) (K : Kernel) (A : List Assumption) (mem0 : Mem0) (X : Execution)
    (g : Nat) (e : Event) : Prop :=
  ∃ Y, Consistent L K A mem0 Y ∧ (Y.tr g).take (X.tr g).length = X.tr g ∧
    Y.get (g, (X.tr g).length) = some e

section
variable (M : Timed mode K A L)

/-- **The time of lane `g` after its first `k` events** (`threadTime` at `k`). -/
@[expose] def timeAt (X : Execution) (g k : Nat) : Nat :=
  match V5.Frame.stateAt M.code X g k with
  | some (some d) => M.time g d
  | some none => 0
  | none =>
    match V5.Frame.stateAt M.code X g (k - 1) with
    | some (some d) => M.time g d + 1
    | _ => 0

end

/-- The time of a lane is its time after all its events. -/
theorem threadTime_eq_timeAt : threadTime M X g = timeAt M X g (X.tr g).length := by
  unfold threadTime timeAt
  rfl

/-- The state after `k` events depends only on the first `k` events. -/
theorem stateAt_congr5 {C : (g : Nat) → V5.SiteMachine mode K A L g} {k : Nat}
    (h : (Y.tr g).take k = (X.tr g).take k) :
    V5.Frame.stateAt C Y g k = V5.Frame.stateAt C X g k := by
  unfold V5.Frame.stateAt
  rw [h]

/-- The time after `k` events depends only on the first `k` events. -/
theorem timeAt_congr {k : Nat} (h : (Y.tr g).take k = (X.tr g).take k) :
    timeAt M Y g k = timeAt M X g k := by
  have h' : (Y.tr g).take (k - 1) = (X.tr g).take (k - 1) := by
    have := congrArg (List.take (k - 1)) h
    simpa only [List.take_take, Nat.min_eq_left (Nat.sub_le k 1)] using this
  unfold timeAt
  rw [stateAt_congr5 h, stateAt_congr5 h']

/-- **An extension that keeps a lane's trace as a prefix has the lane's time at its end.** -/
theorem timeAt_ext (h : (Y.tr g).take (X.tr g).length = X.tr g) :
    timeAt M Y g (X.tr g).length = threadTime M X g := by
  rw [threadTime_eq_timeAt]
  exact timeAt_congr (by simp [h])

/-- A lane with a next event is launched. -/
theorem NextEv.lt {e : Event} (h : NextEv L K A mem0 X g e) : g < L.threads := by
  obtain ⟨Y, hY, -, he⟩ := h
  exact V5.Frame.lt_of_get hY he

/-- **The time of a lane at its next event**: the extension has the lane's time there. -/
theorem NextEv.time {e : Event} (h : NextEv L K A mem0 X g e) :
    ∃ Y, Consistent L K A mem0 Y ∧ Y.get (g, (X.tr g).length) = some e ∧
      timeAt M Y g (X.tr g).length = threadTime M X g := by
  obtain ⟨Y, hY, hp, he⟩ := h
  exact ⟨Y, hY, he, timeAt_ext hp⟩

section
variable (M : Timed mode K A L)

/-- **A channel's blocker shape at a wait on `m` with parity `q`**: `m` has a state, and when its
phase has the poll's parity the lane has a blocker. -/
@[expose] def WaitBlk (X : Execution) (g : Nat) (m : Loc) (q : Nat) : Prop :=
  ∃ before, stateBefore (X.objects m) (X.objects m).length = some before ∧
    (before.phase % 2 = q % 2 → Blk M X g)

end

/-- **A lagging producer of the waiter's cluster is a blocker**, against the waiter's time. -/
theorem blk_of_lagsN (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X) (hg : g < L.threads)
    (hne : X.tr g ≠ []) {y : Nat} (hy : y < L.threads)
    (hc : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hl : Lags M X y (threadTime M X g)) : Blk M X g :=
  .inr ⟨y, pending_of_noExit hX hg hne hy hc (hl hub).1, (hl hub).2⟩

/-- **The schedule of a hand-off on `m`, with the waiter's fact on its time**: `τ` is monotone; a
waiter is no earlier than `τ` of its successful polls; a producer is earlier than `τ` of its
counted events plus `δ`; a producer that exits has made at least `U` counted events; a waiter has
fewer than `U + δ` successful polls. -/
structure LagN (M : Timed mode K A L) (X : Execution) (m : Loc) (δ : Nat)
    (prod cons : Nat → Prop) (τ : Nat → Nat) (U : Nat) (cnt : Event → Bool) : Prop where
  /-- The schedule is monotone. -/
  mono : ∀ a b, a ≤ b → τ a ≤ τ b
  /-- A waiter is no earlier than `τ` of its successful polls. -/
  wait : ∀ g, cons g → τ (V5.okPolls m (X.tr g)) ≤ threadTime M X g
  /-- A producer is earlier than `τ` of its counted events plus `δ`. -/
  early : ∀ y, prod y → y < L.threads → threadTime M X y < τ ((X.tr y).countP cnt + δ)
  /-- A producer that exits has made at least `U` counted events. -/
  exit : ∀ y k pc, prod y → X.get (y, k) = some ⟨pc, .exit⟩ → U ≤ (X.tr y).countP cnt
  /-- A waiter has fewer than `U + δ` successful polls. -/
  bound : ∀ g, cons g → V5.okPolls m (X.tr g) < U + δ

/-- **A producer short of the waited use is a blocker** of a waiter of `m`. -/
theorem LagN.blk {m : Loc} {δ : Nat} {prod cons : Nat → Prop} {τ : Nat → Nat} {U : Nat}
    {cnt : Event → Bool} (H : LagN M X m δ prod cons τ U cnt) (hX : Consistent L K A mem0 X)
    (hub : ¬ HasUb X) (hg : g < L.threads) (hc : cons g) (hne : X.tr g ≠ [])
    {y : Nat} (hy : prod y) (hyt : y < L.threads)
    (hcl : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hshort : (X.tr y).countP cnt + δ ≤ V5.okPolls m (X.tr g)) : Blk M X g := by
  refine blk_of_lagsN hX hub hg hne hyt hcl fun _ => ⟨fun k pc hx => ?_, ?_⟩
  · have h1 := H.exit y k pc hy hx
    have h2 := H.bound g hc
    omega
  · exact (H.early y hy hyt).trans_le ((H.mono _ _ hshort).trans (H.wait g hc))

/-! ### The warp collectives of two lanes of a warp -/

/-- The collectives a lane has made by its position `k`. -/
abbrev collCount (X : Execution) (x k : Nat) : Nat := ((X.tr x).take k).countP isWarpColl

/-- Lane `g`'s state `d` before its `k`-th event is at a warp collective: the event is one, or the
trace ends there and the state is at one. -/
@[expose] def CollPos (M : Timed mode K A L) (X : Execution) (AtColl : ∀ g, (M.code g).D → Prop)
    (g k : Nat) (d : (M.code g).D) : Prop :=
  V5.Frame.stateAt M.code X g k = some (some d) ∧
    ((∃ e, X.get (g, k) = some e ∧ isWarpColl e = true) ∨ (k = (X.tr g).length ∧ AtColl g d))

/-- **The facts of two lanes `g` and `h` of a warp.** -/
structure WarpPair (mem0 : Mem0) (M : Timed mode K A L) (X : Execution)
    (AtColl : ∀ g, (M.code g).D → Prop) (S : ∀ g, (M.code g).D → CollShape) (g h : Nat) :
    Prop where
  /-- Two lanes at their `n`-th collective are at one position, with one static part. -/
  pc : ∀ {k k' : Nat} {d : (M.code g).D} {d' : (M.code h).D}, CollPos M X AtColl g k d →
    CollPos M X AtColl h k' d' →
    ((X.tr g).take k).countP isWarpColl = ((X.tr h).take k').countP isWarpColl →
    (M.code g).pc d = (M.code h).pc d' ∧ S g d = S h d'
  /-- Of two lanes at one collective, when one is released, the other is. -/
  released : ∀ {d : (M.code g).D} {d' : (M.code h).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') → AtColl h d' →
    (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl → Step.Released L X g →
    Step.Released L X h ∨ ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
  /-- A lane exits after more collectives than a lane at one has made. -/
  exit : ∀ {k pc : Nat} {d : (M.code g).D} {d' : (M.code h).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP isWarpColl < ((X.tr h).take k).countP isWarpColl
  /-- A lane with at most as many collectives that is not at the collective is earlier. -/
  lag : ∀ {d : (M.code g).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl →
    ¬ ((X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtColl h d') →
    V5.Frame.stateAt M.code X h (X.tr h).length ≠ none →
    threadTime M X h < M.time g d
  /-- A pending lane whose machine stopped is released. -/
  dead : V5.Frame.Pending L X h → V5.Frame.stateAt M.code X h (X.tr h).length = none →
    Step.Released L X h

open Classical in
/-- The position and the static part of the `n`-th collective of the warp of key `c`. -/
@[expose] def collAt {κ : Type} (M : Timed mode K A L) (X : Execution) (key : Nat → κ)
    (AtColl : ∀ g, (M.code g).D → Prop) (S : ∀ g, (M.code g).D → CollShape) (c : κ) (n : Nat) :
    Nat × CollShape :=
  if h : ∃ g k, ∃ d : (M.code g).D, g < L.threads ∧ key g = c ∧ CollPos M X AtColl g k d ∧
      ((X.tr g).take k).countP isWarpColl = n then
    let g := Classical.choose h
    let d : (M.code g).D := Classical.choose (Classical.choose_spec h).choose_spec
    ((M.code g).pc d, S g d)
  else (0, .shfl .up 0 0)

/-- A fired template's static part is its event's. -/
theorem fires_shape {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState} (hf : Fires pc m e o)
    (hc : isWarpColl e = true) : ∃ s, tmplShape m = some s ∧ kindShape e.kind = some s := by
  obtain ⟨epc, ek⟩ := e
  cases m <;> simp only [Fires] at hf <;>
    aesop (add norm simp [tmplShape, kindShape, isWarpColl])

/-- **The classification of the states of the lanes `P` of one warp** by their collectives:
`cn n` is the pc of the warp's `n`-th collective, `slot n` its time. -/
structure WarpCls (M : Timed mode K A L) (m : Mem0) (X : Execution) (P : Nat → Prop)
    (AtColl : ∀ g, (M.code g).D → Prop) (cn : Nat → Option Nat) (slot : Nat → Nat) : Prop where
  /-- A state is at a collective exactly when its pc is the one of its count. -/
  at_ : ∀ {x k σ}, P x → V5.Frame.stateAt M.code X x k = some (some σ) →
    (AtColl x σ ↔ cn (collCount X x k) = some ((M.code x).pc σ))
  /-- A collective event is fired from a state at a collective. -/
  isP : ∀ {x k σ e}, P x → V5.Frame.stateAt M.code X x k = some (some σ) →
    X.get (x, k) = some e → isWarpColl e = true → AtColl x σ
  slot_mono : ∀ {a b}, a < b → (cn b).isSome = true → slot a < slot b
  time_at : ∀ {x k σ}, P x → V5.Frame.stateAt M.code X x k = some (some σ) → AtColl x σ →
    M.time x σ = slot (collCount X x k)
  time_lt : ∀ {x k σ}, P x → V5.Frame.stateAt M.code X x k = some (some σ) → ¬ AtColl x σ →
    ∀ n, (cn n).isSome = true → collCount X x k ≤ n → M.time x σ < slot n
  /-- A lane exits after every collective of the warp. -/
  exit : ∀ {y k pc σ}, P y → V5.Frame.stateAt M.code X y k = some (some σ) →
    X.get (y, k) = some ⟨pc, .exit⟩ → ∀ n, (cn n).isSome = true → n < collCount X y k
  /-- Of two lanes of the warp at one collective, when one is released, the other is. -/
  released : ∀ {x y} {σ : (M.code x).D} {σ' : (M.code y).D}, P x → P y → SameWarp L x y →
    V5.Frame.stateAt M.code X x (X.tr x).length = some (some σ) → AtColl x σ →
    V5.Frame.stateAt M.code X y (X.tr y).length = some (some σ') → AtColl y σ' →
    (X.tr y).countP isWarpColl = (X.tr x).countP isWarpColl → Step.Released L X x →
    Step.Released L X y ∨ ∃ Y, Consistent L K A m Y ∧ X.le Y ∧
      X.size L < Y.size L
  /-- A pending lane whose machine stopped is released. -/
  dead : ∀ {y}, P y → V5.Frame.Pending L X y →
    V5.Frame.stateAt M.code X y (X.tr y).length = none → Step.Released L X y

/-- **The collectives of two lanes of a warp**, from a classification; the static part is a
function of the pc. -/
theorem warpPair_of_cls {m : Mem0} {h : Nat} {AtColl : ∀ g, (M.code g).D → Prop}
    {P : Nat → Prop} {S : ∀ g, (M.code g).D → CollShape}
    {cn : Nat → Option Nat} {slot : Nat → Nat} (C : WarpCls M m X P AtColl cn slot)
    (hS : ∀ {x y σ σ'}, (M.code x).pc σ = (M.code y).pc σ' → S x σ = S y σ')
    (ht : V5.Frame.Tracked M.code X) (hs : SameWarp L g h) (hAg : P g) (hAh : P h) :
    WarpPair m M X AtColl S g h := by
  have hh := hs.1.2.1
  have hPos : ∀ {x k σ}, P x → CollPos M X AtColl x k σ →
      cn (collCount X x k) = some ((M.code x).pc σ) := by
    rintro x k σ hA ⟨hσ, ⟨e, he, hc⟩ | ⟨-, hat⟩⟩
    · exact (C.at_ hA hσ).mp (C.isP hA hσ he hc)
    · exact (C.at_ hA hσ).mp hat
  refine ⟨fun {k k' σ σ'} hP hP' hn => ?_, fun {σ σ'} hσ hcg hσ' hch hn hrel =>
    C.released hAg hAh hs hσ hcg hσ' hch hn hrel,
    fun {k pc σ σ'} hσ hcg hσ' he => ?_, fun {σ} hσ hcg hle hno hnn => ?_,
    fun hph hσ' => C.dead hAh hph hσ'⟩
  · have e1 := hPos hAg hP
    have e2 := hPos hAh hP'
    have hpc : (M.code g).pc σ = (M.code h).pc σ' := by
      rw [show collCount X g k = collCount X h k' from hn] at e1
      exact Option.some.inj (e1.symm.trans e2)
    exact ⟨hpc, hS hpc⟩
  · have hc := (C.at_ hAg hσ).mp hcg
    have := C.exit hAh hσ' he (collCount X g (X.tr g).length) (by rw [hc]; rfl)
    simpa [collCount] using this
  · have hc := (C.at_ hAg hσ).mp hcg
    cases hσ' : V5.Frame.stateAt M.code X h (X.tr h).length with
    | none => exact absurd hσ' hnn
    | some o =>
      cases o with
      | none => exact absurd hσ' (ht h _ hh)
      | some σ' =>
        refine lt_of_eq_of_lt (threadTime_of (M := M) hσ') ?_
        rw [C.time_at hAg hσ hcg]
        have hle' : collCount X h (X.tr h).length ≤ collCount X g (X.tr g).length := by
          simpa [collCount] using hle
        by_cases hch : AtColl h σ'
        · have hne : collCount X h (X.tr h).length ≠ collCount X g (X.tr g).length := fun heq =>
            hno ⟨by simpa [collCount] using heq, σ', hσ', hch⟩
          rw [C.time_at hAh hσ' hch]
          exact C.slot_mono (lt_of_le_of_ne hle' hne) (by rw [hc]; rfl)
        · exact C.time_lt hAh hσ' hch _ (by rw [hc]; rfl) hle'

/-- **The barrier event of a lane of the warp in the record of a ready one**: of the same ordinal
and generation. -/
private theorem record_lane (hX : Consistent L K A mem0 X) {g h j pc id : Nat}
    {cnt : Option Nat} {md : BarMode} (hg : g < L.threads) (hsw : SameWarp L g h)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt md⟩) (hr : Ready L X (g, j))
    (hnx : ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) :
    ∃ j' key, CtaBarArrivalK L X (g, j) key ∧ CtaBarArrivalK L X (h, j') key ∧
      key % 16 = id ∧
      (∃ pc' cnt' md', X.get (h, j') = some ⟨pc', .bar id cnt' md'⟩) ∧
      ((X.tr h).take j').countP (Execution.isBarId id) =
        ((X.tr g).take j).countP (Execution.isBarId id) := by
  have hh := hsw.1.2.1
  have hcta : h / L.block = g / L.block := hsw.1.2.2.symm
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).mpr hg
  obtain ⟨hnd, hsrcs, last, hlast⟩ := hX.ctaBar.2 _ hc
  have hneeds : Needs L X (g, j) = ctaBarNeeds L X (g, j) md := by
    simp only [Needs, he, KindNeeds]
  obtain ⟨x, -, i, r, y, hi, hmem, rfl, hy1, hy⟩ := hr (.node _) (by
    rw [hneeds]
    unfold ctaBarNeeds
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨h, mem_warpLanes_of_sameWarp (sameWarp_symm hsw), rfl⟩))
  obtain ⟨yh, yj⟩ := y
  simp only at hy1
  subst hy1
  simp only at hi hmem
  have hsrc := hsrcs r (List.mem_of_getElem? hi)
  have hyr : (yh, yj) ∈ r.refs := by
    rcases hy with hy | ⟨j0, g0, -, hex⟩
    · exact hy
    · obtain ⟨-, -, pc0, h0⟩ := hsrcs _ (List.mem_of_getElem? hex)
      exact absurd h0 (hnx _ _)
  obtain ⟨s, t, hat, hperf⟩ := CtaBarrier.run_at_record hlast hi
  cases r with
  | exit x0 y0 =>
    exfalso
    obtain ⟨-, -, pc0, h0⟩ := hsrc
    simp only [CtaBarrier.Record.refs, List.mem_singleton] at hmem
    rw [← hmem, he] at h0
    cases h0
  | arrival id' w count lanes =>
    obtain ⟨⟨g0, y0⟩, hm0, hy0⟩ := List.mem_map.mp hmem
    obtain ⟨⟨g1, y1⟩, hm1, hy1⟩ := List.mem_map.mp hyr
    simp only at hy0 hy1
    subst hy0 hy1
    obtain ⟨hg0, ht0, pc0, md0, h0⟩ := hsrc _ hm0
    obtain ⟨hg1, ht1, pc1, md1, h1⟩ := hsrc _ hm1
    simp only at h0 h1 ht0 ht1 hg0 hg1
    have hid : id' = id := by
      rw [he] at h0
      simp only [Option.some.injEq, Event.mk.injEq, Kind.bar.injEq] at h0
      exact h0.2.1.symm
    subst hid
    have hl0 := (CtaBarrier.perform_arrival_lanes hperf).2.1 _ hm0
    have hl1 := (CtaBarrier.perform_arrival_lanes hperf).2.1 _ hm1
    simp only at hl0 hl1
    have o0 := cta_prefix_id_arrival_count (id := id') hX hc hi hmem hat hg0 ht0 hl0.2.2 rfl
    have o1 := cta_prefix_id_arrival_count (id := id') hX hc hi hyr hat hg1 ht1 hl1.2.2 rfl
    rw [hl0.2.1] at o0
    rw [hl1.2.1] at o1
    have hlt : id' < 16 := hX.ctaBar.arrival_id_lt hi
    refine ⟨yj, id' + 16 * (s.slots id').generation,
      CtaBarArrivalK.of_generation hX.ctaBar hg hlt
        ⟨i, s, w, count, lanes, g0, hi, hat, hm0, rfl, t, hperf⟩,
      CtaBarArrivalK.of_generation hX.ctaBar hh hlt (by
        simp only [hcta]; exact ⟨i, s, w, count, lanes, g1, hi, hat, hm1, rfl, t, hperf⟩),
      by omega, ⟨pc1, count, md1, h1⟩, ?_⟩
    rw [← o0, ← o1]

/-- **A barrier event ready for a lane is ready for a lane of its warp** that has not exited, at its
event of the same form and ordinal. -/
theorem bar_ready_lane (hX : Consistent L K A mem0 X) {g h j j' pc pc' id : Nat}
    {cnt cnt' : Option Nat} {md : BarMode} (hg : g < L.threads) (hsw : SameWarp L g h)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt md⟩) (hr : Ready L X (g, j))
    (he' : X.get (h, j') = some ⟨pc', .bar id cnt' md⟩)
    (hord : ((X.tr h).take j').countP (Execution.isBarId id) =
      ((X.tr g).take j).countP (Execution.isBarId id))
    (hnx : ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) : Ready L X (h, j') := by
  have hcta : h / L.block = g / L.block := hsw.1.2.2.symm
  obtain ⟨y, key, hk, hk', hid, ⟨pc1, cnt1, md1, h1⟩, ho⟩ := record_lane hX hg hsw he hr hnx
  obtain rfl : y = j' := NamedBar.ordinal_unique (X := X) (g := h) h1 he'
    (by simp [Execution.isBarId]) (by simp [Execution.isBarId]) (ho.trans hord.symm)
  cases md with
  | arrive => exact NamedBar.ready_of_arrivalK hX.ctaBar he' hk'
  | sync =>
    have hneeds : Needs L X (g, j) = ctaBarNeeds L X (g, j) .sync := by
      simp only [Needs, he, KindNeeds]
    obtain ⟨key2, hk2, hd⟩ := hr (.cond _) (by
      rw [hneeds]
      unfold ctaBarNeeds
      exact List.mem_append_right _ (List.mem_cons_self ..))
    have hkK : CtaBarK L X (g, j) key := ⟨hk.1, ⟨cnt, pc, by rw [hid]; exact he⟩, hk.2.2⟩
    obtain rfl : key2 = key := CtaBarK.key_unique hX.ctaBar hk2 hkK
    refine NamedBar.ready_of_released hX.ctaBar he' (key := key2)
      ⟨hk'.1, ⟨cnt', pc', ?_⟩, hk'.2.2⟩ (by simpa only [hcta] using hd)
    rw [hid]; exact he'

/-! ### The asynchronous obligations -/

/-- **An open tensor obligation steps**: none is open, every copy being notified. -/
theorem tensor_stepsV {sel : Nat → Bool} (hA : Assumption.WfStep sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hts : TensorSources L mem0 X)
    (ho : PTX.Descent.Obl L X .tensor) : Steps M mem0 X .tensor :=
  (ho fun _ _ _ hi => Maximal.tensor_all_notified_inOrder hA hmax hts hi).elim

/-- **An open commit obligation steps**: none is open, every commit being notified. -/
theorem commit_stepsV {sel : Nat → Bool} (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X)
    (hst : ∀ x i, AsyncCopy.TracksMma X x i → X.async.mmaStarted x = true)
    (hprev : ∀ (g j j' pc pc' : Nat) (sp sp' : TcCommit.Spec) (rank : Fin 16) (m : Loc),
      X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → sel pc = true →
      X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ → j < j' →
      TcCommit.target sp' rank = some m → ∃ m', TcCommit.target sp rank = some m')
    (ho : PTX.Descent.Obl L X .commit) : Steps M mem0 X .commit :=
  (ho fun _ _ _ _ hi ht => Maximal.commit_notified_inOrderQ hA hmax hprev hi ht
    fun x hx => hst x _ hx).elim

/-- **An open Tensor Memory obligation steps**, for a `cta_group::1` kernel. -/
theorem tmem_one_stepsV {sel : Nat → Bool} {w : Nat} (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hto : Tmem.One.Tmem1Ops L X w) (hcg : L.clusterGridValid)
    (htc : ¬ AlignedMismatch L K X) (ho : PTX.Descent.Obl L X .tmem) :
    Steps M mem0 X .tmem := by
  have hX := hmax.1
  simp only [PTX.Descent.Obl, Tmem.Pair.Drained, not_forall] at ho
  obtain ⟨⟨g, k⟩, pc, grp, dst, act, he, hnc⟩ := ho
  have hg := V5.Frame.lt_of_get hX he
  have hperf : ¬ Tmem.Pair.Performed L X (g, k) := fun h =>
    hnc (Tmem.One.covered_of_performed hX hto h)
  have hlast : k = (X.tr g).length - 1 := by
    have h1 := len_of_get he
    simp only at h1
    by_contra hne
    exact hperf (hX.tmemPairBlocking.performed he (by simp only; omega))
  have hlt0 : 0 < (X.tr g).length := by
    have h1 := len_of_get he
    simp only at h1
    omega
  rw [hlast] at he hperf
  clear hlast hnc
  generalize hK : (X.tr g).length - 1 = k' at he hperf
  have hk : X.TcK (g, k') (((X.tr g).take k').countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
  by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
      ∃ j, X.TcK (h, j) (((X.tr g).take k').countP isTcColl)
  · rw [← hK] at he hperf hk hall
    obtain ⟨c, r, hR⟩ := Tmem.One.entry_readyG hX hto hcg htc hg he hperf hk hall
    obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
      (hA.quiet hX Tmem.Pair.le_recordEntry rfl (Execution.quietExt_of_tr rfl))
    exact .inl ⟨Y, hY, hle, hsize⟩
  · obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧
        ∀ j, ¬ X.TcK (h, j) (((X.tr g).take k').countP isTcColl) := by
      by_contra hcon
      push Not at hcon
      exact hall fun h hh hw => hcon h hh hw
    have hle : (X.tr h).countP isTcColl ≤ ((X.tr g).take k').countP isTcColl := by
      by_contra hlt
      obtain ⟨j, e, hj, he', hjk⟩ :=
        NamedBar.exists_ordinal isTcColl (X.tr h) (Nat.lt_of_not_le hlt)
      exact hnh j ⟨⟨e, hj, he'⟩, hjk⟩
    have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := fun j pc hj =>
      htc ⟨.tc, .inr ⟨(g, k'), (h, j), _, hsw, he, rfl, rfl, ⟨pc, hj⟩, hle⟩⟩
    have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlt0
    have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hsw) hnx
    exact .inr ⟨X, .thread h, hmax, hph, rank_thread_lt_tmem hph.1⟩

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.RescaleSkip -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- Whether the rescale decision of a sent and a received word skips the rescale: the minimum
and the compare at pc 2256 and 2257, run on a lane that holds only the two words. -/
@[expose] noncomputable def rescaleSkip (L : Launch) (sent recv : Value) : Bool := Id.run do
  let t : TState := {pc := 2256, regs := fun r =>
    if r = 1544 then some sent else if r = 1545 then some recv else none}
  let some mi := kernel.code[2256]? | return false
  let some cmp := kernel.code[2257]? | return false
  let .ok u := execLocalA Assumptions.all L 0 t mi.op | return false
  let .ok s := execLocalA Assumptions.all L 0 u cmp.op | return false
  return decide (s.regs 170 = some (.pred true))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- **The evidence that lane `h`, at index `t`, took the rescale decision the other way** from the
lane at index `j` of lane `g`: its skipping shuffle at the same barrier ordinal, or its store wait
as its last collective event. -/
@[expose] def Dissent (L : Launch) (X : Execution) (g j h t : Nat) : Prop :=
  (∃ v a b c r ok, X.get (h, v) = some ⟨2255, .shfl .bfly a b c r ok⟩ ∧
    rescaleSkip L a r = true ∧ ((X.tr h).take v).countP (Execution.isBarId 0) =
      ((X.tr g).take j).countP (Execution.isBarId 0)) ∨
  ∃ u kd, X.get (h, u) = some ⟨2329, kd⟩ ∧
    ((X.tr h).take u).countP isTcColl + 1 = ((X.tr h).take t).countP isTcColl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- **The evidence that lane `h`, at index `t`, is past the rescale decision of its round**: its
last barrier-zero event is the optional rendezvous, or it skipped the rescale with no barrier-zero
event since. -/
@[expose] def PostVisit (L : Launch) (X : Execution) (h t : Nat) : Prop :=
  (∃ u kd, X.get (h, u) = some ⟨2326, kd⟩ ∧ ((X.tr h).take u).countP (Execution.isBarId 0) + 1 =
    ((X.tr h).take t).countP (Execution.isBarId 0)) ∨
  ∃ v a b c r ok, X.get (h, v) = some ⟨2255, .shfl .bfly a b c r ok⟩ ∧
    rescaleSkip L a r = true ∧ ((X.tr h).take v).countP (Execution.isBarId 0) =
      ((X.tr h).take t).countP (Execution.isBarId 0)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The use of slot `S` that a tensor copy's write is of. -/
@[expose] noncomputable def copyUseOf (X : Execution) (S : SingleTmaRing.Slot) : AsyncCopy.Ref → Nat
  | .thread _ => 0
  | .async e _ => SingleTmaRing.copyUse X S e

/-- The use of slot `S` that an MMA operand read is of. -/
@[expose] noncomputable def readUseOf (X : Execution) (S : SingleTmaRing.Slot) : AsyncCopy.Ref → Nat
  | .thread _ => 0
  | .async e _ => SingleTmaRing.readUse X S e

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The swizzled byte offset of a thread's row inside one 2048-byte group of the query tile. -/
@[expose] def qSwz (t : Nat) : Nat := ((16 * t) &&& 2032) ^^^ ((2 * t) &&& 112)

/-- The group (a multiple of 2048 bytes from the tile base) of the `m`-th query store. -/
@[expose] def qGroup (m : Nat) : Nat := m % 2 * 4 + m / 2

theorem qSwz_spec : ∀ t < 128, qSwz t < 2048 ∧ qSwz t % 16 = 0 := by decide +kernel

theorem qGroup_lt : ∀ m < 8, qGroup m < 8 := by decide +kernel

theorem qGroup_inj : ∀ m < 8, ∀ m' < 8, qGroup m = qGroup m' → m = m' := by
  decide

theorem qSwz_inj : ∀ t < 128, ∀ t' < 128, qSwz t = qSwz t' → t = t' := by
  decide +kernel

/-- **The offset of a query store's byte determines the thread, the store and the element.** -/
theorem qOff_inj {m m' t t' w w' b b' : Nat} (hm : m < 8) (hm' : m' < 8) (ht : t < 128)
    (ht' : t' < 128) (hw : w < 4) (hw' : w' < 4) (hb : b < 4) (hb' : b' < 4)
    (h : 2048 * qGroup m + qSwz t + 4 * w + b =
      2048 * qGroup m' + qSwz t' + 4 * w' + b') :
    t = t' ∧ m = m' ∧ w = w' := by
  obtain ⟨s1, s2⟩ := qSwz_spec t ht
  obtain ⟨s1', s2'⟩ := qSwz_spec t' ht'
  have hg : qGroup m = qGroup m' := by omega
  have hs : qSwz t = qSwz t' := by omega
  exact ⟨qSwz_inj t ht t' ht' hs, qGroup_inj m hm m' hm' hg, by omega⟩

theorem qSwz_onto : ∀ s < 128, ∃ t < 128, qSwz t = 16 * s := by decide +kernel

theorem qGroup_onto : ∀ g < 8, ∃ m < 8, qGroup m = g := by decide

/-- **Every byte of the query tile is a byte of one query store.** -/
theorem qOff_onto {off : Nat} (h : off < 16384) : ∃ t m w b, t < 128 ∧ m < 8 ∧ w < 4 ∧ b < 4 ∧
    off = 2048 * qGroup m + qSwz t + 4 * w + b := by
  obtain ⟨m, hm, hg⟩ := qGroup_onto (off / 2048) (by omega)
  obtain ⟨t, ht, hs⟩ := qSwz_onto (off % 2048 / 16) (by omega)
  exact ⟨t, m, off % 16 / 4, off % 4, ht, hm, by omega, by omega, by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The own operand a shuffle with immediate lane offset `n` records is the register it names; a
shuffle that fires has read it. -/
theorem shfl_operand {L : Launch} {g : Nat} {t : TState} {o : Option TState} {e : Event}
    {mode mode0 : ShflMode} {a w : Value} {b c src dst bv : Nat} {m} {n : Int} {pc : Nat}
    {ok : Bool}
    (one : readBits L g t 32 (.imm n) = .ok m) (tn : m.toNat = bv)
    (hf : Fires pc (shflTmpl L g t mode0 dst none (.reg src) (.imm n) (.imm 31) (.imm (-1))) e o)
    (kind : e.kind = .shfl mode a b c w ok) :
    t.regs src = some a ∧ mode = mode0 ∧ b = bv ∧ c = 31 := by
  have mask : readBits L g t 32 (.imm (-1)) = .ok 4294967295 := rfl
  have clamp : readBits L g t 32 (.imm 31) = .ok 31 := rfl
  have bad {f} (h : e.kind = .ub f) : False := by rw [kind] at h; cases h
  cases ha : t.regs src with
  | none =>
    have h : readValue L g t 32 (.reg src) = .error .uninitialized := by
      simp [readValue,readReg,ha]; rfl
    simp only [shflTmpl,mask,one,clamp,h] at hf
    exact (bad (congrArg Event.kind hf.1)).elim
  | some x =>
    have h : readValue L g t 32 (.reg src) = .ok x := by simp [readValue,readReg,ha]; rfl
    simp only [shflTmpl,mask,one,clamp,h] at hf
    split_ifs at hf <;> try exact (bad (congrArg Event.kind hf.1)).elim
    obtain ⟨_,_,eq,_⟩ := hf
    rw [eq] at kind
    cases kind
    exact ⟨rfl,rfl,tn,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- The code at `pc` is a plain global load of `w / 8` bytes through the 64-bit register `base`
with offset zero. -/
@[expose] def globalLoad (pc base w : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ =>
    a.rule == some .threadAccess && a.locSpace? == some .global &&
      a.addr.base == .reg base 64 && a.kind == .load && a.sem == .weak && !a.nc &&
      a.addr.off == 0 && a.elem.width == w
  | _ => false

theorem global_load_at {pc base w : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (h : globalLoad pc base w = true) :
    ∃ a : MemAccess, ins.op = .mem a ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.addr.off = 0 ∧ a.elem.width = w := by
  unfold globalLoad at h
  rw [hc] at h
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [] at h <;> try contradiction
  rename_i a
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨a, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A plain global load through a register reads at the register's address.** -/
theorem global_load_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc base w x : Nat} {ins : Instr} {e : Event} {o : Option TState} {acc : Acc}
    {bs : List (Option Byte)}
    (hc : kernel.code[pc]? = some ins) (h : globalLoad pc base w = true) (hsub : t.sub = 0)
    (reg : t.regs base = some (V5.Core.b64 x)) (hx : x < 2 ^ 64)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) (hk : e.kind = .rd acc bs) :
    acc.loc = ⟨.global, 0, x⟩ ∧ acc.size = w / 8 := by
  obtain ⟨a, hop, hr, hl, hb, hkd, hs, hnc, hoff, hw⟩ := global_load_at hc h
  rw [hop] at hf
  have hm : eventTmpl A L g t (.mem a) = loadTmpl A L g t .global false w a.regs base 0 := by
    change memTmpl A L g t a = _
    rw [memTmpl_direct_weakLoad hr hl hb hkd hs, hnc, hw, hoff]
  rw [hm] at hf
  have hea := V5.Core.effAddr_global (L := L) (g := g) reg hx
  simp only [loadTmpl, hea, bind, Except.bind, elemAcc, hsub, Bool.false_eq_true,
    ↓reduceIte] at hf
  split_ifs at hf <;>
    simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, Fires] at hf
  · have hu : e.kind = .ub .misaligned := congrArg Event.kind hf.1
    rw [hk] at hu
    cases hu
  · obtain ⟨_, _, he, _⟩ := hf
    rw [he] at hk
    cases hk
    simp [Loc.at]

/-- **A plain global load reads, or faults.** -/
theorem global_load_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc base w : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins) (h : globalLoad pc base w = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f := by
  obtain ⟨a, hop, hr, hl, hb, hkd, hs, hnc, hoff, hw⟩ := global_load_at hc h
  rw [hop, eventTmpl, memTmpl_direct_weakLoad hr hl hb hkd hs, hnc, hw, hoff] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨_, bs, congrArg Event.kind he⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.Slots -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib.Slots

/-- The dense prologue schedule reaches its publishing barrier at 281. -/
@[expose] def prologue := 100
@[expose] def publish := 281
@[expose] def enter := 285
@[expose] def reuse := 289

@[expose] def stride := 400
@[expose] def frame (r : Nat) := 1000 + stride*r
@[expose] def mma (r : Nat) := frame r + 100
@[expose] def softmax (r : Nat) := frame r + 200
@[expose] def finish := frame 8589934596

/-- The loader issues eight copies in four elected pairs in this band. -/
@[expose] def emptyWait (r : Nat) := frame r
@[expose] def readyArrival (r : Nat) := frame r + 2
@[expose] def readyCopy (r p : Nat) (second : Bool) :=
  frame r + (6 + 4*p + p/2 + (if second then 1 else 0))
@[expose] def readyWait (r : Nat) := mma r + 1
@[expose] def scoreCommit (r : Nat) := mma r + 13
@[expose] def scoreWait (r : Nat) := softmax r + 64
@[expose] def probArrival (r : Nat) := softmax r + 90
/-- PV consumes block r during MMA iteration r+1. -/
@[expose] def probWait (r : Nat) := mma (r+1) + 15
@[expose] def emptyCommit (r : Nat) := mma (r+1) + 27
@[expose] def doneCommit (i : Nat) := mma i + 28
@[expose] def doneWait (i : Nat) := softmax i + 70
@[expose] def finalCommit := finish - 92
@[expose] def finalWait := finish

theorem kv_ready (r : Nat) (p : Fin 4) (b : Bool) :
    readyArrival r < readyWait r ∧ readyCopy r p b < readyWait r := by
  have := p.isLt
  cases b <;> simp [readyArrival,readyCopy,readyWait,mma] <;> omega

theorem kv_empty (r : Nat) : emptyCommit r < emptyWait (r+3) := by
  simp [emptyCommit,emptyWait,mma,frame,stride]; omega

theorem scores (r : Nat) : scoreCommit r < scoreWait r := by
  simp [scoreCommit,scoreWait,mma,softmax]

theorem probs (r : Nat) : probArrival r < probWait r := by
  simp [probArrival,probWait,softmax,mma,frame,stride]; omega

theorem done (i : Nat) : doneCommit i < doneWait i := by simp [doneCommit,doneWait,mma,softmax]

theorem final_order : finalCommit < finalWait := by decide

end PTX.Kernels.InklingRelDecode.Proof.Lib.Slots

end
end

/-! ## Lib.RegisterFacts -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.RegisterFacts

open PTX.V5.Cert (At Holds)

theorem holds_mem {R : Nat → Option Value} {F : List (Nat × Value)}
    (h : Holds R F) {r : Nat} {v : Value} (hm : (r, v) ∈ F) : R r = some v := by
  induction F with
  | nil => simp at hm
  | cons entry F ih =>
    rcases entry with ⟨q, w⟩
    rcases List.mem_cons.mp hm with he | he
    · cases he
      exact h.1
    · exact ih h.2 he

theorem holds_of_mem {R : Nat → Option Value} {F : List (Nat × Value)}
    (h : ∀ r v, (r, v) ∈ F → R r = some v) : Holds R F := by
  induction F with
  | nil => trivial
  | cons entry F ih =>
    rcases entry with ⟨r, v⟩
    exact ⟨h r v (by simp), ih (fun q w hm => h q w (List.mem_cons_of_mem _ hm))⟩

theorem holds_append (R : Nat → Option Value) (F G : List (Nat × Value)) :
    Holds R (F ++ G) ↔ Holds R F ∧ Holds R G := by
  constructor
  · intro h
    exact ⟨holds_of_mem fun r v hm => holds_mem h (List.mem_append_left _ hm),
      holds_of_mem fun r v hm => holds_mem h (List.mem_append_right _ hm)⟩
  · rintro ⟨hF, hG⟩
    apply holds_of_mem
    intro r v hm
    exact (List.mem_append.mp hm).elim (holds_mem hF) (holds_mem hG)

theorem at_mono {t : TState} {pc : Nat} {F G : List (Nat × Value)}
    (h : At t pc F) (hG : Holds t.regs G) : At t pc G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hG⟩

/-- The current values of the registers live at a boundary. -/
@[expose] def factsFrom (live : List Nat) (val : Nat → Value) : List (Nat × Value) :=
  live.map fun r => (r, val r)

theorem factsFrom_keys (live : List Nat) (val : Nat → Value) :
    (factsFrom live val).map Prod.fst = live := by
  simp [factsFrom, List.map_map, Function.comp_def]

theorem mem_factsFrom {live : List Nat} {val : Nat → Value} {r : Nat}
    (h : r ∈ live) : (r, val r) ∈ factsFrom live val :=
  List.mem_map.mpr ⟨r, h, rfl⟩

theorem holds_of_pointwise {R : Nat → Option Value} {live : List Nat}
    {val : Nat → Value} (h : ∀ r ∈ live, R r = some (val r)) :
    Holds R (factsFrom live val) := by
  apply holds_of_mem
  intro r v hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  cases he
  exact h r hq

theorem holds_factsFrom_mono {R : Nat → Option Value} {live live' : List Nat}
    {val : Nat → Value} (h : Holds R (factsFrom live val)) (hsub : ∀ r ∈ live', r ∈ live) :
    Holds R (factsFrom live' val) :=
  holds_of_pointwise fun r hr => holds_mem h (mem_factsFrom (hsub r hr))

@[expose] def valueEx (base : Nat → Value) (F : List (Nat × Value)) (r : Nat) : Value :=
  (F.lookup r).getD (base r)

@[expose] def lookupD (F : List (Nat × Value)) (r : Nat) : Value :=
  (F.lookup r).getD (.bits 32 0)

theorem mem_of_lookup {F : List (Nat × Value)} {r : Nat} {v : Value}
    (h : F.lookup r = some v) : (r, v) ∈ F := by
  obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

theorem lookup_holds {R : Nat → Option Value} {F : List (Nat × Value)} (h : Holds R F)
    {r : Nat} {v : Value} (hv : F.lookup r = some v) : R r = some v :=
  holds_mem h (mem_of_lookup hv)

theorem lookup_some {F : List (Nat × Value)} {r : Nat} (hr : r ∈ F.map Prod.fst) :
    ∃ v, F.lookup r = some v := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
  have hs : (F.lookup r).isSome := List.lookup_isSome_iff.mpr ⟨p, hp, by simp [he]⟩
  exact Option.isSome_iff_exists.mp hs

/-- Updating other registers leaves a protected register unchanged. -/
theorem foldl_update_other {α : Type} {f : α → Nat} {v : α → Option Value}
    {R : Nat → Option Value} {r : Nat} :
    ∀ xs : List α, (∀ x ∈ xs, f x ≠ r) →
      (xs.foldl (fun regs x => Function.update regs (f x) (v x)) R) r = R r
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.foldl_cons, foldl_update_other xs (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (h x List.mem_cons_self).symm]

end PTX.Kernels.InklingRelDecode.Proof.RegisterFacts

end
end

/-! ## Lib.EpiData5 -/

section

public section

/-! # The epilogue's floating data and floating steps (`Lib/EpiData5.lean`)

`D32` (an `.f32` datum of four bytes, no slice) and `D64` (64 bits, or a pair of `D32`) are the
data facts the strict window of the epilogue carries; they are native copies of the Flow tags
`Dat32`/`Dat64` (a caller bridges by unfolding). The three floating steps whose outcome is a matter
of the floating rules (the row-sum test at 2568, the reciprocal at 2602 and the products at 2642
to 2673) are the fields of `EpiFloat`, which the window takes as a hypothesis. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX

noncomputable section

/-- An `.f32` datum of four bytes that is no slice. -/
@[expose] def D32 (x : Value) : Prop :=
  (∃ c, classify .f32 x = .ok c) ∧ x.bytes = 4 ∧ ∀ w o n, x ≠ .slice w o n

/-- A 64-bit datum: a bit pattern, or a pair of `D32`. -/
@[expose] def D64 (x : Value) : Prop :=
  (∃ y, x = .bits 64 y) ∨ ∃ lo hi, x = .pair lo hi ∧ D32 lo ∧ D32 hi

/-! ## The floating steps -/

/-- **The floating steps of the epilogue**, for the states `R` of the lane: the row-sum test
`setp.unord.eq.f32` (pc 2568) writes a predicate, the reciprocal (pc 2602) of the selected row sum
writes a datum, and each packed product (pcs 2642 to 2673, destination `5152 - pc`, sources 2378
and `5019 - pc`) of 64-bit data writes a 64-bit datum. -/
structure EpiFloat (L : Launch) (g : Nat) (R : TState → Prop) : Prop where
  setp : ∀ t ins, t.pc = 2568 → t.fault = none → kernel.code[2568]? = some ins →
    (∃ x, t.regs 1915 = some x ∧ D32 x) →
    ∃ b, execLocalA Assumptions.all L g t ins.op = .ok (PTX.next (setReg t 178 (.pred b)))
  rcp : ∀ t ins, R t → t.pc = 2602 → t.fault = none → kernel.code[2602]? = some ins →
    (∃ x, t.regs 1762 = some x ∧ (D32 x ∨ ∃ a, x = .bits 32 a)) →
    ∃ v, execLocalA Assumptions.all L g t ins.op = .ok (PTX.next (setReg t 1761 v)) ∧ D32 v
  mul : ∀ pc t ins, 2642 ≤ pc → pc ≤ 2673 → R t → t.pc = pc → t.fault = none →
    kernel.code[pc]? = some ins → (∃ x, t.regs 2378 = some x ∧ D64 x) →
    (∃ y, t.regs (5019 - pc) = some y ∧ D64 y) →
    ∃ v, execLocalA Assumptions.all L g t ins.op = .ok (PTX.next (setReg t (5152 - pc) v)) ∧
      D64 v

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end

/-! ## Lib.LeafMiscA -/

section

public section

/-! # No MMA of the code reuses a collector buffer

A static scan: every `tcgen05.mma` of the code has the collector usage `fill` or `discard` for A
and B, so every issue's `Collectors` reuse nothing and `CollectorSafe` holds
(`collectorSafe_of_scan`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Cert

noncomputable section

private theorem noReuseCode : kernel.code.all (fun i => noReuseOp i.op) = true := by
  decide +kernel

/-- **No MMA issue reuses a collector buffer.** -/
theorem mmaNoReuse {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false :=
  mmaNoReuse_of_scan hX noReuseCode hi

/-- **`CollectorSafe`**: no issue reuses a buffer. -/
theorem collectorSafe_mma {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.CollectorSafe X :=
  collectorSafe_of_scan hX noReuseCode

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- **Eight disjoint 8192-byte boxes inside the K and V tiles of a slot cover them.** Counting:
the boxes hold 65536 bytes and the two tiles have no more. -/
theorem boxes_cover {kb vb : Nat} (hkv : kb + 32768 ≤ vb) (a : Fin 8 → Nat)
    (hin : ∀ i, ∀ t < 8192, (kb ≤ a i + t ∧ a i + t < kb + 32768) ∨
      (vb ≤ a i + t ∧ a i + t < vb + 32768))
    (hd : ∀ i j, i ≠ j → a i + 8192 ≤ a j ∨ a j + 8192 ≤ a i) {x : Nat}
    (hx : (kb ≤ x ∧ x < kb + 32768) ∨ (vb ≤ x ∧ x < vb + 32768)) :
    ∃ i, a i ≤ x ∧ x < a i + 8192 := by
  by_contra none
  push Not at none
  let T : Finset Nat := (Finset.Ico kb (kb + 32768) ∪ Finset.Ico vb (vb + 32768)).erase x
  have hT : T.card = 65535 := by
    have hx' : x ∈ Finset.Ico kb (kb + 32768) ∪ Finset.Ico vb (vb + 32768) := by
      simp only [Finset.mem_union, Finset.mem_Ico]
      exact hx
    rw [Finset.card_erase_of_mem hx', Finset.card_union_of_disjoint]
    · simp
    · exact Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [Finset.mem_Ico] at h1 h2
        omega
  have hS : (Finset.univ.biUnion fun i : Fin 8 => Finset.Ico (a i) (a i + 8192)).card = 65536 := by
    rw [Finset.card_biUnion]
    · simp
    · intro i _ j _ ne
      exact Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [Finset.mem_Ico] at h1 h2
        rcases hd i j ne with h | h <;> omega
  have sub : (Finset.univ.biUnion fun i : Fin 8 => Finset.Ico (a i) (a i + 8192)) ⊆ T := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_univ, true_and] at hy
    obtain ⟨i, h1, h2⟩ := hy
    have := hin i (y - a i) (by omega)
    simp only [T, Finset.mem_erase, Finset.mem_union, Finset.mem_Ico]
    refine ⟨fun h => ?_, ?_⟩
    · have := none i
      omega
    · omega
  have := Finset.card_le_card sub
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! Tensor copies target the shared memory of the issuing CTA. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- A tensor copy to the CTA's own shared memory without multicast. -/
@[expose] def localCopyOp : Op → Bool
  | .cpTensor false _ _ _ _ _ _ _ none _ _ => true
  | _ => false

/-- **Every tensor copy of the code is a local copy.** -/
theorem kernel_copy_local :
    V5.Domain.OpPcsFast kernel.code
      (fun op => V5.isTensorClass (V5.opEventClass op) && !localCopyOp op) [] = true := by
  decide +kernel

/-- The destination of a tensor copy without cluster addressing is in the thread's own CTA. -/
theorem tensorLoadCopy_base {L : Launch} {g : Nat} {t : TState} {grp : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t false grp dst off map cs mb moff lm = .ok (a, s)) :
    s.sharedBase.cta = g / L.block := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Bool.false_eq_true, ↓reduceIte] at h
  repeat' (first | split at h | (cases h; done))
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals exact (V5.Domain.sharedEffAddr_local ‹sharedEffAddr L g t false dst off = .ok _›).2

/-- **The shared base of a local copy's issue is in its issuer's CTA.** -/
theorem fires_copy_base {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hl : localCopyOp op = true)
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) : s.sharedBase.cta = g / L.block := by
  cases op with
  | cpTensor cl grp dst off map cs mb moff mc mode pol =>
    cases cl
    · cases mc
      · simp only [eventTmpl, tensorTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hf
        cases hp : cachePolicyRead L g t pol with
        | error f =>
          simp only [hp, ofExec, Fires] at hf
          rw [hf.1] at hk
          cases hk
        | ok u =>
          simp only [hp] at hf
          cases hc : tensorLoadCopy L g t false grp dst off map cs mb moff mode with
          | error f =>
            simp only [hc, ofExec, Fires] at hf
            rw [hf.1] at hk
            cases hk
          | ok p =>
            obtain ⟨a', s'⟩ := p
            simp only [hc] at hf
            split at hf
            · simp only [ofExec, Fires] at hf
              rw [hf.1] at hk
              cases hk
              exact tensorLoadCopy_base hc
            · simp only [ofExec, Fires] at hf
              rw [hf.1] at hk
              cases hk
      · simp [localCopyOp] at hl
    · simp [localCopyOp] at hl
  | _ => simp [localCopyOp] at hl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The Tensor Memory words that stores, copies and shifts leave are 4 bytes wide

A `tcgen05.st` of the program never has the packed 16-bit shape (a static scan), so it stores
4-byte values (`tcSt_value_bytes_of_scan`); a `tcgen05.cp` word is four bytes (`cpWord_bytes`);
the program issues no `tcgen05.shift` (a static scan). So every Tensor Memory write leaves a
4-byte word as soon as the MMA results do (`tmem_words`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Cert TcMma
open PTX.Kernels.InklingRelDecode

variable {l : Launch} {m : Mem0} {X : Execution}

private theorem notPackedCode : kernel.code.all (fun i => notPackedTcSt i.op) = true := by
  decide +kernel

private theorem noShiftCode : kernel.code.all (fun ins => !tcShiftOp ins.op) = true := by
  decide +kernel

/-- **A copy's word is four bytes wide.** -/
theorem cpWord_bytes {c : TcCopy.Spec} {bytes : List (Option Byte)} {row col : Nat} {v : Value}
    (h : TcCopy.cpWord c bytes row col = some v) : v.bytes = 4 :=
  PTX.V5.Cert.cpWord_bytes h

/-- **A store's value is four bytes wide.** -/
theorem tcSt_value_bytes (hX : Consistent l kernel Assumptions.all m X) {st : EvId} {a : Nat}
    {vals : List Value} {sh : TcShape} (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) :
    v.bytes = 4 :=
  tcSt_value_bytes_of_scan hX notPackedCode hs hv

/-- An MMA cell of kind `f16` with bf16 inputs and an f32 accumulator is evaluated by the ideal
real rule (`idealArith`, the first assumption), whose results are f32 words. -/
theorem eval_bytes {d : Descriptor} (hk : d.kind = .f16 .bf16 .f32) {acc : Bool}
    {a b : List (Option Byte)} {old : Option Value} {row col : Nat} {v : Value}
    (h : eval Assumptions.all d acc a b old row col = .ok v) : v.bytes = 4 := by
  simp only [eval, hk, Assumptions.all, Assumptions.idealArith, Assumption.idealReal,
    List.findSome?_cons, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte,
    Option.getD_some] at h
  simp only [Assumption.execIdealMma, hk, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | split at h | cases h)
  all_goals rfl

/-- **The MMA results are 4-byte words** when every MMA has kind `f16` with an f32
accumulator. -/
theorem result_bytes
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Result l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  cases h with
  | overwrite hi _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulate hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulateStored hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he

/-- **Every Tensor Memory write leaves a 4-byte word**, given that every MMA has kind `f16` with
an f32 accumulator. -/
theorem tmem_words (hX : Consistent l kernel Assumptions.all m X)
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Wrote l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  rcases h with h | ⟨a, vals, sh, j, hs, hj, -⟩ |
    ⟨c, k, cta, ops, row, col, lane, h1, h2, h3, h4, h5, h6, h7, hw⟩ | ⟨-, -, ⟨⟨sp, hsp, -⟩, -⟩, -⟩
  · exact result_bytes hkind s cell v h
  · exact tcSt_value_bytes hX hs (List.mem_of_getElem? hj)
  · exact cpWord_bytes hw
  · obtain ⟨pc, he⟩ := hsp
    exact (no_shift_of_code hX noShiftCode he sp rfl).elim

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.MBarrier PTX.MbarRing

/-- A single producer's arrival events cover every completed phase. This needs
only its unit-object history and fault-free records, independently of its consumers. -/
theorem unit_phase_le {K A L m X l g δ st} (hX : Consistent L K A m X)
    (o : Unit.Obj X l 1 (fun _ => g) δ) (free : ∀ r ∈ X.objects l, r.fault=none)
    (hs : stateBefore (X.objects l) (X.objects l).length=some st) :
    st.phase≤V5.arrivals l (X.tr g) := by
  have units : arrivalUnits (X.objects l) = (X.objects l).countP (Unit.unitsOf g) := by
    rw [arrivalUnits_eq_length (fun r hr c tx _ ha =>
      (o.arrive_rec (List.mem_iff_getElem?.mp hr).choose_spec ha).1),
      ←List.countP_eq_length_filter]
    apply List.countP_congr
    intro r hr
    by_cases counted : countedArrive r=true
    · obtain ⟨_,c,tx,act⟩ := countedArrive_iff.mp counted
      obtain ⟨_,_,_,j,_,_,id,_⟩ := o.arrive_rec (List.mem_iff_getElem?.mp hr).choose_spec act
      simp only [Unit.unitsOf,counted,objectThreadSelected_iff.mpr ⟨j,id⟩,Bool.true_and]
    · simp [Unit.unitsOf,Bool.eq_false_iff.mpr counted]
  have ⟨pending,account⟩ := ((X.objects_checked hX l).accounted o.noInval le_rfl).2 st hs
  rw [PairTmaRing.expected_of_init hX o.init o.noInval hs] at pending account
  rw [unitsBefore,List.take_length,units,Unit.unitsOf_eq_arrivals hX free] at account
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.TcMma

/-- The 16-bit zero reads as the bf16 number 0. -/
theorem valFloat_bf16_zero : valFloat .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok 0 := by
  have h : FloatFmt.bf16.layout.decode 0 = some (.zero false) := by
    simp [FloatFmt.layout, Layout.decode, Layout.fieldVal]
  have hc : classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .bf16) (n := 0) (by norm_num) h
  rw [valFloat_of_classify (fmt := .bf16) (x := .zero false) (by intro f y hh; cases hh) hc]
  simp [FVal.finite, pure, Except.pure]

/-- **An element whose two bytes are a half of the 32-bit zero is the bf16 number 0.** -/
theorem zero_elem {o : FloatFmt} {op : Operand} {bytes : List (Option Byte)} {row k p : Nat}
    (hp : p = 0 ∨ p = 2)
    (h0 : bytes[2 * (row * 16 + k)]? = some (some (.bits 32 (BitVec.ofNat 64 0), p)))
    (h1 : bytes[2 * (row * 16 + k) + 1]? = some (some (.bits 32 (BitVec.ofNat 64 0), p + 1))) :
    Assumption.idealMmaElement (.f16 .bf16 o) op bytes row k = .ok 0 := by
  have hb : elementBytes (.f16 .bf16 o) bytes row k =
      [some (.bits 32 (BitVec.ofNat 64 0), p), some (.bits 32 (BitVec.ofNat 64 0), p + 1)] := by
    rw [← take_two h0 h1]
    simp [elementBytes, Kind.k, Kind.width, Nat.mul_comm]
  have hr : rebuild 1 [some ((Value.bits 32 (BitVec.ofNat 64 0)), p),
      some ((Value.bits 32 (BitVec.ofNat 64 0)), p + 1)] = .ok (.bits 16 (BitVec.ofNat 64 0)) := by
    rcases hp with rfl | rfl <;>
      simp [rebuild, rebuild.halves, rebuildBits, littleEndianBits, byteBits, intByte,
        Value.bitPattern, Value.bytes, Value.toBytes, Value.byteAt] <;> rfl
  unfold Assumption.idealMmaElement
  dsimp only
  rw [hb, hr]
  exact valFloat_bf16_zero

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- Before a later event the issuer's completed full-mask shuffles are also present
in each live peer. A peer with a next-event witness cannot satisfy the mask by an exit. -/
public theorem shuffle_credit {L K A m X g h k e ev} (hX : Consistent L K A m X)
    (hw : SameWarp L g h) (hn : NextEv L K A m X g e) (he : X.get (h,k)=some ev) :
    ((X.tr h).take k).countP Execution.isShfl ≤ (X.tr g).countP Execution.isShfl := by
  by_contra! lt
  let c := (X.tr g).countP Execution.isShfl
  have count := V5.Core.countP_take_mono Execution.isShfl (X.tr h)
    (List.getElem?_eq_some_iff.mp he).1.le
  rw [List.take_length] at count
  dsimp only at count
  obtain ⟨b,hb⟩ := Step.exists_shflK (X := X)
    (show c+1≤(X.tr h).countP Execution.isShfl by dsimp [c]; omega)
  obtain ⟨⟨_,_,_,_,_,_,_,get⟩,nb⟩ := id hb
  have b_lt : b < k := by
    change ((X.tr h).take b).countP Execution.isShfl = c at nb
    by_contra! ge
    have mono := V5.Core.countP_take_mono Execution.isShfl (X.tr h) ge
    omega
  have ready : Ready L X (h,b) := hX.dependency.ready _ (by simp [Returned,get,Kind.resume])
  have lane : laneOf L g<32 := Nat.mod_lt _ (by decide)
  have need := maskNeeds_mem L shflClass X (h,b) get rfl lane
    (Nat.testBit_two_pow_sub_one 32 _ ▸ decide_eq_true lane)
  have need' : Need.node (fun t => ∃ j, t=.thread (warpLane L h (laneOf L g),j) ∧
      MaskWait L shflClass X (warpLane L h (laneOf L g),j) (h,b)) ∈ Needs L X (h,b) := by
    simpa only [Needs,get,KindNeeds] using need
  obtain ⟨_,_,j,rfl,mask⟩ := ready _ need'
  rw [Step.warpLane_of_sameWarp (sameWarp_symm hw)] at mask
  obtain ⟨_,_,_,_,atb,hj⟩ := mask
  obtain ⟨rfl,sh⟩ := (maskK_shflClass _ _ _ _).mp atb.1
  rcases hj with vote|⟨_,ex⟩
  · obtain ⟨_,⟨⟨_,_,_,_,_,_,_,hj⟩,ord⟩⟩ := (maskK_shflClass _ _ _ _).mp vote.1
    have num := sh.2.symm.trans nb
    have next := V5.Core.countP_take_succ (p := Execution.isShfl) hj rfl
    have len := (List.getElem?_eq_some_iff.mp hj).1
    have max := V5.Core.countP_take_mono Execution.isShfl (X.tr g) (Nat.succ_le_of_lt len)
    rw [List.take_length] at max
    dsimp only at next max ord
    dsimp [c] at num
    change ((X.tr g).take (j+1)).countP Execution.isShfl ≤ (X.tr g).countP Execution.isShfl at max
    exact (Nat.not_lt_of_ge max) (by omega)
  · obtain ⟨p,exit,_⟩ := (maskExitK_shflClass _ _ _ _).mp ex
    obtain ⟨Y,hY,pref,later⟩ := hn
    have len := (List.getElem?_eq_some_iff.mp exit).1
    have keep : Y.get (g,j)=some ⟨p,.exit⟩ := by
      change (Y.tr g)[j]?=_
      change (X.tr g)[j]?=_ at exit
      rw [←pref,List.getElem?_take,ite_eq_left len] at exit
      exact exit
    have last := Execution.exit_last hY hw.1.1 keep
    have more := (List.getElem?_eq_some_iff.mp later).1
    dsimp only at len more last
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.LocalFacts -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.LocalFacts

open PTX.Proof
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (run run_rtg tauStep Machine execLocalA_select SegFreePc)
open RegisterFacts

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A silent path preserves the possibility of reaching undefined behaviour. -/
theorem dead_of_rtg {t u : TState} (h : Relation.ReflTransGen (Tau K A L g) t u)
    (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) u) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  obtain ⟨v, f, hv, hf⟩ := hd
  exact ⟨v, f, h.trans hv, hf⟩

/-- A local instruction whose step fails kills the thread. -/
theorem dead_of_error {t : TState} {op : Op} {f : Fault}
    (hc : K.code[t.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (hf : t.fault = none)
    (he : execLocalA A L g t op = .error f) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  Machine.dead_of_ub (f := f) (by simp [out, hf, hc, guardHolds, hl, he, pure, Except.pure])

/-- A local instruction whose step succeeds is one local step. -/
theorem tau_of_ok {t t1 : TState} {op : Op} (hc : K.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hf : t.fault = none) (he : execLocalA A L g t op = .ok t1) :
    out K A L g t = .tau t1 := by
  simp [out, hf, hc, guardHolds, hl, he, pure, Except.pure]

/-- From every state at `s` with facts `F`: under `C`, `n` local steps reach a state at `b`
with facts `G`; without `C` the thread is dead. -/
@[expose] def SegD (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) (C : Prop) : Prop :=
  ∀ t, At t s F → (C → ∃ t', run K A L g n t = some t' ∧ At t' b G) ∧
    (¬ C → Machine.Dead (K := K) (A := A) (L := L) (g := g) t)

/-- From every state at `s` with facts `F`, `n` local steps reach a state at `b` with facts
`G`. -/
@[expose] def Seg (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ t, At t s F → ∃ t', run K A L g n t = some t' ∧ At t' b G

/-- A segment specified only on paths that continue to its endpoint. -/
@[expose] def SegU (K : Kernel) (A : List Assumption) (L : Launch) (g s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ t, At t s F → (∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ At u b G) ∨
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t

variable {a b c n : Nat} {F G H : List (Nat × Value)}

theorem SegU.comp (h : SegU K A L g a F b G) (h' : SegU K A L g b G c H) :
    SegU K A L g a F c H := by
  intro t ht
  rcases h t ht with ⟨u, hr, hu⟩ | hd
  · rcases h' u hu with ⟨s, hr', hs⟩ | hd
    · exact .inl ⟨s, hr.trans hr', hs⟩
    · exact .inr (dead_of_rtg hr hd)
  · exact .inr hd

namespace Havoc

/-- The landing PC and clobbered registers of a successful assumption segment. -/
structure Hook where
  stop : Nat
  writes : List Nat

/-- A sparse table accounts for any assumption selecting a segment at a scalar boundary. -/
@[expose] def Hooks (A : List Assumption) (L : Launch) (g : Nat) (tab : Nat → Option Hook) : Prop :=
  ∀ t a u, t.sub = 0 → t.acc = [] → a ∈ A → a.segmentRule L g t = some (.ok u) →
    ∃ h, tab t.pc = some h ∧ u.pc = h.stop ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ h.writes → u.regs r = t.regs r

@[expose] def straight : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

private theorem lands {op : Op} {t u : TState} (hs : straight op = true)
    (h : LocalFrame op t u) : u.pc = t.pc + 1 := by
  rcases h.pc with h | h
  · unfold nextPc at h
    split at h
    · cases hs
    · exact h
  · unfold BrxTarget at h
    split at h
    · cases hs
    · exact h.elim

/-- Check a decoded stretch in one pass, including hook endpoints and write footprints. -/
@[expose] def check (tab : Nat → Option Hook) (keep : List Nat) (a b : Nat)
    (ops : List Instr) : Bool :=
  (ops.zipIdx a).all fun (ins, pc) =>
    ins.guard.isNone && ins.op.isLocal && straight ins.op &&
      (writesRegs ins.op).all (fun r => !keep.contains r) &&
      match tab pc with
      | none => true
      | some h => pc < h.stop && h.stop ≤ b && h.writes.all (fun r => !keep.contains r)

private theorem localFrameOfRule (hA : RulesFrame A) {t u : TState} {op : Op}
    (h : execLocalRule A L g t op = .ok u) : LocalFrame op t u := by
  unfold execLocalRule at h
  split at h
  · rename_i v hv
    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hv
    exact hA a ha L g t op u (h ▸ hr)
  · exact execLocal_frame h

/-- A successful hook may skip several instructions, but must land inside the checked stretch.
The carry flag is unconstrained at a scalar boundary, as in `At`. -/
theorem cross {tab : Nat → Option Hook} {keep : List Nat} (hA : RulesFrame A)
    (hh : Hooks A L g tab) (hlen : b ≤ K.code.length)
    (hc : check tab keep a b ((K.code.drop a).take (b-a)) = true)
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (ht : At t t.pc []) :
    (∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ At u b [] ∧
      ∀ r ∈ keep, u.regs r = t.regs r) ∨ Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  by_cases he : t.pc = b
  · exact .inl ⟨t, .refl, he ▸ ht, fun _ _ => rfl⟩
  have hlt : t.pc < b := by omega
  let ins := K.code[t.pc]'(by omega)
  have hcode : K.code[t.pc]? = some ins := List.getElem?_eq_getElem (by omega)
  have hm : (ins, t.pc) ∈ (((K.code.drop a).take (b-a)).zipIdx a) := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨ha, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  obtain ⟨⟨⟨⟨hguard, hl⟩, hs⟩, hw⟩, hhook⟩ := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp hc _ hm
  have hg := Option.isNone_iff_eq_none.mp hguard
  have hcode' : K.code[t.pc]? = some ⟨none, ins.op⟩ := by
    rw [hcode, ← hg]
  cases hex : execLocalA A L g t ins.op with
  | error f => exact .inr (dead_of_error hcode' hl ht.2.2.2.1 hex)
  | ok u =>
    have tau := tau_of_ok hcode' hl ht.2.2.2.1 hex
    have step : t.pc < u.pc ∧ u.pc ≤ b ∧ At u u.pc [] ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
      unfold execLocalA at hex
      split at hex
      · rename_i v hv
        obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
        obtain ⟨h, htab, hpc, hsub, hacc, hf, hreg⟩ :=
          hh t asmp u ht.2.1 ht.2.2.1 ham (hex ▸ hr)
        simp only [htab, Bool.and_eq_true, decide_eq_true_eq] at hhook
        exact ⟨hpc ▸ hhook.1.1, hpc ▸ hhook.1.2, ⟨rfl, hsub, hacc, hf.trans ht.2.2.2.1, trivial⟩,
          fun r hr => hreg r (fun hw => by
            have hn := List.all_eq_true.mp hhook.2 r hw
            simp only [List.contains_iff_mem.mpr hr, Bool.not_true, Bool.false_eq_true] at hn)⟩
      · have frame := localFrameOfRule hA hex
        have hpc := lands hs frame
        refine ⟨by omega, by omega, ⟨rfl, frame.sub.trans ht.2.1, frame.acc.trans ht.2.2.1,
          frame.fault.trans ht.2.2.2.1, trivial⟩, fun r hr => frame.regs r ?_⟩
        intro hm
        have h := List.all_eq_true.mp hw r hm
        simp only [List.contains_iff_mem.mpr hr, Bool.not_true, Bool.false_eq_true] at h
    obtain ⟨hp, hub, hu, hr⟩ := step
    rcases cross hA hh hlen hc (ha.trans hp.le) hub hu with ⟨s, hl', hs', hr'⟩ | hd
    · exact .inl ⟨s, .head tau hl', hs', fun r h => (hr' r h).trans (hr r h)⟩
    · exact .inr (Machine.dead_of_tau tau hd)
termination_by b - t.pc
decreasing_by omega

end Havoc

/-- Carry selected input facts over the checked stretch. -/
theorem SegU.of_havoc {tab : Nat → Option Havoc.Hook} (hA : RulesFrame A)
    (hh : Havoc.Hooks A L g tab) (hab : a ≤ b) (hlen : b ≤ K.code.length)
    (hc : Havoc.check tab (G.map Prod.fst) a b ((K.code.drop a).take (b-a)) = true)
    (hG : ∀ p ∈ G, p ∈ F) : SegU K A L g a F b G := by
  intro t ht
  rcases Havoc.cross hA hh hlen hc ht.1.ge (ht.1 ▸ hab)
      ⟨rfl, ht.2.1, ht.2.2.1, ht.2.2.2.1, trivial⟩ with ⟨u, hl, hu, hr⟩ | hd
  · refine .inl ⟨u, hl, at_mono hu ?_⟩
    have keep (p) (hp : p ∈ G) : u.regs p.1 = some p.2 := by
      rw [hr _ (List.mem_map_of_mem hp)]
      exact holds_mem ht.2.2.2.2 (hG p hp)
    clear hr hc hG
    induction G with
    | nil => trivial
    | cons p ps ih =>
      exact ⟨keep p List.mem_cons_self, ih (fun x hx => keep x (List.mem_cons_of_mem _ hx))⟩
  · exact .inr hd

/-- An instruction that continues at the next position. -/
@[expose] def noJump : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

/-- The instructions `ins` are local, no jump, and none writes a register of `rs`. -/
@[expose] def frameB (ins : List Instr) (rs : List Nat) : Bool :=
  ins.all fun i => i.op.isLocal && noJump i.op && rs.all fun r => !(writesRegs i.op).contains r

private theorem nextPc_noJump {op : Op} (h : noJump op = true) (pc : Nat) :
    nextPc op pc = pc + 1 := by
  cases op <;> simp_all [noJump, nextPc]

private theorem brx_noJump {op : Op} (h : noJump op = true) (pc : Nat) : ¬ BrxTarget op pc := by
  cases op <;> simp_all [noJump, BrxTarget]

/-- **One local step of a no-jump instruction** keeps the registers it does not write. -/
private theorem tau_frame (hA : RulesFrame A) {t t1 : TState} {ins : Instr}
    (hc : K.code[t.pc]? = some ins) (hl : ins.op.isLocal = true) (hj : noJump ins.op = true)
    (hS : SegFreePc A t.pc) (ht : tauStep K A L g t = some t1) (hf : t.fault = none) :
    t1.pc = t.pc + 1 ∧ t1.fault = none ∧ ∀ r, r ∉ writesRegs ins.op → t1.regs r = t.regs r := by
  unfold tauStep out at ht
  rw [hf, hc] at ht
  simp only at ht
  cases hg : guardHolds t ins.guard with
  | error e => rw [hg] at ht; cases ht
  | ok b =>
    rw [hg] at ht
    cases b with
    | false =>
      simp only [Option.some.injEq] at ht
      subst ht
      exact ⟨rfl, hf, fun _ _ => rfl⟩
    | true =>
      simp only [hl, ↓reduceIte] at ht
      cases he : execLocalA A L g t ins.op with
      | error e => rw [he] at ht; cases ht
      | ok t' =>
        rw [he] at ht
        simp only [Option.some.injEq] at ht
        subst ht
        have fr := execLocalA_frame hA he hS
        refine ⟨?_, fr.fault.trans hf, fr.regs⟩
        rcases fr.pc with h | h
        · rw [h, nextPc_noJump hj]
        · exact absurd h (brx_noJump hj _)

/-- **A straight-line run keeps the registers its code does not write.** -/
private theorem run_frame (hA : RulesFrame A) {rs : List Nat} :
    ∀ (n : Nat) (s : Nat) (ins : List Instr) (t t' : TState),
      (K.code.drop s).take n = ins → ins.length = n → frameB ins rs = true →
      (∀ i < n, SegFreePc A (s + i)) → t.pc = s → t.fault = none →
      run K A L g n t = some t' → ∀ r ∈ rs, t'.regs r = t.regs r
  | 0, _, _, t, t', _, _, _, _, _, _, h => by
    simp only [run, Option.some.injEq] at h; subst h; intros; rfl
  | n + 1, s, ins, t, t', hcode, hlen, hB, hS, hpc, hf, h => by
    simp only [run] at h
    cases ht : tauStep K A L g t with
    | none => rw [ht] at h; cases h
    | some t1 =>
      rw [ht, Option.bind_some] at h
      have hs : s < K.code.length := by
        have := congrArg List.length hcode
        simp only [List.length_take, List.length_drop, hlen] at this
        omega
      rw [List.drop_eq_getElem_cons hs, List.take_succ_cons] at hcode
      subst hcode
      have hk : K.code[s]? = some K.code[s] := List.getElem?_eq_getElem hs
      simp only [frameB, List.all_cons, Bool.and_eq_true] at hB
      obtain ⟨⟨⟨hl, hj⟩, hw⟩, hB⟩ := hB
      have hS0 := hS 0 (by omega)
      rw [Nat.add_zero, ← hpc] at hS0
      have hk' : K.code[t.pc]? = some K.code[s] := by rw [hpc]; exact hk
      obtain ⟨hpc1, hf1, hfr⟩ := tau_frame hA hk' hl hj hS0 ht hf
      have ih := run_frame hA n (s + 1) _ t1 t' rfl
        (by simp only [List.length_cons] at hlen; omega) hB
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hS (i + 1) (by omega))
        (by rw [hpc1, hpc]) hf1 h
      intro r hr
      rw [ih r hr, hfr r]
      have := List.all_eq_true.mp hw r hr
      simpa using this

/-- **A piece with facts on registers its code does not write**: the facts `H` hold at both ends. -/
theorem SegD.frame (hA : RulesFrame A) {n s b : Nat} {F G H : List (Nat × Value)} {C : Prop}
    {ins : List Instr} (h : SegD K A L g n s F b G C) (hcode : (K.code.drop s).take n = ins)
    (hlen : ins.length = n) (hB : frameB ins (H.map Prod.fst) = true)
    (hS : ∀ i < n, SegFreePc A (s + i)) :
    SegD K A L g n s (F ++ H) b (G ++ H) C := by
  intro t ht
  have hF : At t s F := at_mono ht ((holds_append _ _ _).mp ht.2.2.2.2).1
  refine ⟨fun hc => ?_, (h t hF).2⟩
  obtain ⟨t', hr, ht'⟩ := (h t hF).1 hc
  refine ⟨t', hr, ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1,
    (holds_append _ _ _).mpr ⟨ht'.2.2.2.2, ?_⟩⟩
  have hH := ((holds_append _ _ _).mp ht.2.2.2.2).2
  have hfr := run_frame hA n s ins t t' hcode hlen hB hS ht.1 ht.2.2.2.1 hr
  refine holds_of_mem fun r v hrv => ?_
  rw [hfr r (List.mem_map_of_mem (f := Prod.fst) hrv)]
  exact holds_mem hH hrv

theorem run_local {t u : TState} {pc : Nat} {F : List (Nat × Value)} {op : Op}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (ht : At t pc F)
    (hx : execLocalA A L g t op = .ok u) : run K A L g 1 t = some u := by
  have hτ := tau_of_ok (ht.1.symm ▸ hc) hl ht.2.2.2.1 hx
  simp only [run, tauStep, hτ, Option.bind_some]

/-- A single silent step runs the first assumption selecting a segment. -/
theorem run_select {A₁ A₂ : List Assumption} {a : Assumption} {pc : Nat} {t u : TState}
    {F : List (Nat × Value)} {op : Op} (hc : K.code[pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (h : At t pc F) (ha : a.segmentRule L g t = some (.ok u))
    (hfree : SegFreePc A₁ pc) : run K (A₁ ++ a :: A₂) L g 1 t = some u := by
  have hx := execLocalA_select (A₂ := A₂) (fun a hm => hfree a hm L g t h.1) ha (op := op)
  exact run_local hc hl h hx

end PTX.Kernels.InklingRelDecode.Proof.LocalFacts

end
end

/-! ## Lib.PhaseFacts -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.PhaseFacts

open PTX.Proof
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (run tauStep_iff Machine SegFreePc Stops tau_det not_tau_of_stops)
open LocalFacts
open RegisterFacts

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A position in one of the intervals `(lo, n)`. -/
@[expose] def inIvs (ivs : List (Nat × Nat)) (q : Nat) : Bool :=
  ivs.any fun p => decide (p.1 ≤ q ∧ q < p.1 + p.2)

/-- The positions of the intervals. -/
@[expose] def pcsOf (ivs : List (Nat × Nat)) : List Nat := ivs.flatMap fun p => List.range' p.1 p.2

theorem pcsOf_contains (ivs : List (Nat × Nat)) (q : Nat) :
    (pcsOf ivs).contains q = inIvs ivs q := by
  rw [Bool.eq_iff_iff]
  simp only [pcsOf, inIvs, List.contains_iff_mem, List.mem_flatMap, List.mem_range',
    List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, i, hi, rfl⟩
    exact ⟨a, ha, by omega, by omega⟩
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨a, ha, q - a.1, by omega, by omega⟩

/-- The instruction at `q` is an unguarded event instruction. -/
@[expose] def evAtB (K : Kernel) (q : Nat) : Bool :=
  match K.code[q]? with
  | some ins => ins.guard.isNone && !ins.op.isLocal
  | none => false

/-- An instruction that is no indexed branch. -/
@[expose] def noBrx : Op → Bool
  | .brx .. => false
  | _ => true

theorem no_tau_evAt {t t1 : TState} (he : evAtB K t.pc = true) : ¬ Tau K A L g t t1 := by
  intro h
  unfold Tau out at h
  unfold evAtB at he
  cases hf : t.fault with
  | some f => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    cases hc : K.code[t.pc]? with
    | none => rw [hc] at he; cases he
    | some ins =>
      rw [hc] at he h
      dsimp only at h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
        Bool.not_true] at he
      obtain ⟨hg, hl⟩ := he
      simp only [hg, guardHolds, hl, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- The table's facts at a position. -/
@[expose] def phi (keys : Nat → List Nat)
    (post : Nat → Bool) (V1 V2 : Nat → Value) (pc : Nat) :
    List (Nat × Value) :=
  factsFrom (keys pc) (if post pc then V2 else V1)

/-- A state at a scalar boundary with the table's facts of its position. -/
@[expose] def TabAt (keys : Nat → List Nat)
    (post : Nat → Bool) (V1 V2 : Nat → Value)
    (t : TState) : Prop :=
  t.sub = 0 ∧ t.acc = [] ∧ Holds t.regs (phi keys post V1 V2 t.pc)

/-- The Boolean check of one instruction of the region. -/
@[expose] def tabAt (K : Kernel) (ivs : List (Nat × Nat)) (keys : Nat → List Nat)
    (post spec : Nat → Bool)
    (ins : Instr) (pc : Nat) : Bool :=
  spec pc || (if ins.op.isLocal then noBrx ins.op && [nextPc ins.op pc, pc + 1].all fun q =>
      (inIvs ivs q || evAtB K q) && (keys q).all (fun r => (keys pc).contains r &&
        !(writesRegs ins.op).contains r) && (post q == post pc)
    else ins.guard.isSome && [pc + 1].all fun q =>
      (inIvs ivs q || evAtB K q) && (keys q).all (fun r => (keys pc).contains r) &&
        (post q == post pc))

/-- **One pass over the code of each interval.** -/
@[expose] def tabScan (K : Kernel) (ivs : List (Nat × Nat)) (keys : Nat → List Nat)
    (post spec : Nat → Bool) :
    Bool :=
  ivs.all fun p => decide (p.1 + p.2 ≤ K.code.length) &&
    (((K.code.drop p.1).take p.2).zipIdx p.1).all fun x => tabAt K ivs keys post spec x.1 x.2

theorem tabScan_at {ivs : List (Nat × Nat)} {keys post spec}
    (h : tabScan K ivs keys post spec = true) {pc : Nat} (hp : inIvs ivs pc = true) :
    ∃ ins, K.code[pc]? = some ins ∧ tabAt K ivs keys post spec ins pc = true := by
  obtain ⟨p, hp, hq⟩ : ∃ p ∈ ivs, p.1 ≤ pc ∧ pc < p.1 + p.2 := by simpa [inIvs] using hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  have hlt : pc < K.code.length := by omega
  have hc : K.code[pc]? = some K.code[pc] := List.getElem?_eq_getElem hlt
  have hm : (K.code[pc], pc) ∈ ((K.code.drop p.1).take p.2).zipIdx p.1 := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨hq.1, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le hq.1]
    exact hc
  exact ⟨_, hc, List.all_eq_true.mp hp'.2 _ hm⟩

theorem holds_phi {keys post V1 V2 q p} {R R' : Nat → Option Value} (hpost : post q = post p)
    (hH : Holds R (phi keys post V1 V2 p)) (hk : ∀ r ∈ keys q, r ∈ keys p ∧ R' r = R r) :
    Holds R' (phi keys post V1 V2 q) := by
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := hk r' hr'
  rw [h2]
  have := holds_mem hH (mem_factsFrom (val := if post p then V2 else V1) h1)
  simpa only [hpost] using this

/-- **One local step from a position of the region.** -/
theorem tau_tableN (hA : RulesFrame A) {ivs keys post spec V1 V2}
    (hscan : tabScan K ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → SegFreePc A pc)
    {t t1 : TState} (hp : inIvs ivs t.pc = true) (hsp' : spec t.pc = false)
    (hH : TabAt keys post V1 V2 t) (h : Tau K A L g t t1) :
    ((inIvs ivs t1.pc || evAtB K t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
      Machine.Dead (K := K) (A := A) (L := L) (g := g) t1 := by
  obtain ⟨hsub, hacc, hH⟩ := hH
  obtain ⟨ins, hc, hat⟩ := tabScan_at hscan hp
  simp only [tabAt, hsp', Bool.false_or] at hat
  have hS0 := hS _ hp hsp'
  unfold Tau out at h
  cases hf : t.fault with
  | some f => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    rw [hc] at h
    dsimp only at h
    cases hg : guardHolds t ins.guard with
    | error e => rw [hg] at h; cases h
    | ok b =>
      rw [hg] at h
      cases b with
      | false =>
        cases h
        by_cases hl : ins.op.isLocal = true
        · simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
          obtain ⟨-, -, ⟨⟨hq, hk⟩, hpo⟩⟩ := hat
          refine .inl ⟨hq, rfl, rfl, holds_phi (q := t.pc + 1) (by simpa using hpo) hH
            fun r hr => ⟨?_, rfl⟩⟩
          simpa using (hk r hr).1
        · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hat
          obtain ⟨-, ⟨hq, hk⟩, hpo⟩ := hat
          refine .inl ⟨hq, rfl, rfl, holds_phi (q := t.pc + 1) (by simpa using hpo) hH
            fun r hr => ⟨?_, rfl⟩⟩
          simpa using hk r hr
      | true =>
        by_cases hl : ins.op.isLocal = true
        · simp only [hl, ↓reduceIte] at h
          cases he : execLocalA A L g t ins.op with
          | error e => rw [he] at h; cases h
          | ok t' =>
            rw [he] at h
            cases h
            have fr := execLocalA_frame hA he hS0
            simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
              List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
            obtain ⟨hbr, ⟨⟨hq1, hk1⟩, hpo1⟩, ⟨hq2, hk2⟩, hpo2⟩ := hat
            rcases fr.pc with e | e
            · refine .inl ⟨by rw [e]; exact hq1, fr.sub.trans hsub, fr.acc.trans hacc, ?_⟩
              rw [e]
              refine holds_phi (by simpa using hpo1) hH fun r hr => ⟨?_, ?_⟩
              · simpa using (hk1 r hr).1
              · refine fr.regs r fun hmem => ?_
                have := (hk1 r hr).2
                simp [hmem] at this
            · cases hop : ins.op <;> simp_all [noBrx, BrxTarget]
        · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
          cases h

/-- A state of the region with the table's facts. -/
@[expose] def TabGood (K : Kernel) (ivs : List (Nat × Nat)) (keys : Nat → List Nat)
    (post : Nat → Bool)
    (V1 V2 : Nat → Value)
    (t : TState) : Prop :=
  (inIvs ivs t.pc || evAtB K t.pc) = true ∧ TabAt keys post V1 V2 t

/-- **Every local path from a position of the region** reaches, at its first event, the table's
facts, or the thread is dead. -/
theorem rtg_tableJ (hA : RulesFrame A) {ivs keys post spec V1 V2}
    (hscan : tabScan K ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → SegFreePc A pc)
    (hjump : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc →
      t.fault = none → TabAt keys post V1 V2 t →
      (∃ w, Relation.ReflTransGen (Tau K A L g) t w ∧ t ≠ w ∧ TabGood K ivs keys post V1 V2 w) ∨
        Machine.Dead (K := K) (A := A) (L := L) (g := g) t)
    {u t' : TState} (hu : TabGood K ivs keys post V1 V2 u)
    (hr : Relation.ReflTransGen (Tau K A L g) u t') (hs : Stops K A L g t') :
    TabGood K ivs keys post V1 V2 t' ∨ Machine.Dead (K := K) (A := A) (L := L) (g := g) u := by
  have key : ∀ b, Relation.ReflTransGen (Tau K A L g) u b →
      (∃ w, Relation.ReflTransGen (Tau K A L g) b w ∧ TabGood K ivs keys post V1 V2 w) ∨
        Machine.Dead (K := K) (A := A) (L := L) (g := g) u := by
    intro b hb
    induction hb with
    | refl => exact .inl ⟨u, .refl, hu⟩
    | @tail b c hub hbc ih =>
      rcases ih with ⟨w, hw, hg⟩ | hd
      · rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨c', hbc', hcw⟩
        · obtain ⟨hb1, hb2⟩ := hg
          by_cases hp : inIvs ivs b.pc = true
          · by_cases hsp : spec b.pc = true
            · have hfault : b.fault = none := by
                unfold Tau out at hbc
                cases hf : b.fault with
                | none => rfl
                | some f => rw [hf] at hbc; cases hbc
              rcases hjump _ hsp hp b rfl hfault hb2 with ⟨w', hw', hne, hg'⟩ | hd
              · rcases Relation.ReflTransGen.cases_head hw' with rfl | ⟨c', hbc', hcw'⟩
                · exact absurd rfl hne
                · rw [tau_det hbc hbc']; exact .inl ⟨w', hcw', hg'⟩
              · exact .inr (dead_of_rtg hub hd)
            · have hsp' : spec b.pc = false := by simpa using hsp
              rcases tau_tableN hA hscan hS hp hsp' hb2 hbc with h | h
              · exact .inl ⟨c, .refl, h⟩
              · exact .inr (dead_of_rtg (hub.tail hbc) h)
          · exact absurd hbc (no_tau_evAt (by simpa [hp] using hb1))
        · rw [tau_det hbc hbc']; exact .inl ⟨w, hcw, hg⟩
      · exact .inr hd
  rcases key t' hr with ⟨w, hw, hg⟩ | hd
  · rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨d, hd, -⟩
    · exact .inl hg
    · exact absurd hd (not_tau_of_stops hs)
  · exact .inr hd

/-- A dead state's local step leads to a dead state. -/
theorem dead_step {t t1 : TState} (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) t)
    (h : Tau K A L g t t1) : Machine.Dead (K := K) (A := A) (L := L) (g := g) t1 := by
  obtain ⟨s, f, hs, hf⟩ := hd
  rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨c, hc, hcs⟩
  · exfalso
    unfold Tau at h
    rw [hf] at h
    cases h
  · rw [tau_det h hc]
    exact ⟨s, f, hcs, hf⟩

/-- **A run of one step**: the local step from a state at its start reaches the run's end facts,
or the thread is dead. -/
theorem segD_tau_one {pc : Nat} {F G : List (Nat × Value)} {C : Prop}
    (h : SegD K A L g 1 pc F (pc + 1) G C) {t t1 : TState} (hF : At t pc F)
    (ht : Tau K A L g t t1) :
    At t1 (pc + 1) G ∨ Machine.Dead (K := K) (A := A) (L := L) (g := g) t1 := by
  by_cases hC : C
  · obtain ⟨u, hr, hu⟩ := (h t hF).1 hC
    have hTau : Tau K A L g t u := tauStep_iff.mp (by simpa [run] using hr)
    rw [tau_det ht hTau]
    exact .inl hu
  · exact .inr (dead_step ((h t hF).2 hC) ht)


/-- The checker uses the ordinary frame everywhere except the specified scalar steps. -/
theorem tau_table (hA : RulesFrame A) {ivs keys post spec V1 V2}
    (hscan : tabScan K ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → SegFreePc A pc)
    (hspec : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt keys post V1 V2 t → Tau K A L g t t1 →
      ((inIvs ivs t1.pc || evAtB K t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
        Machine.Dead (K := K) (A := A) (L := L) (g := g) t1)
    {t t1 : TState} (hp : inIvs ivs t.pc = true) (hH : TabAt keys post V1 V2 t)
    (h : Tau K A L g t t1) :
    ((inIvs ivs t1.pc || evAtB K t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
      Machine.Dead (K := K) (A := A) (L := L) (g := g) t1 := by
  by_cases hsp : spec t.pc = true
  · exact hspec _ hsp hp t t1 rfl hH h
  · exact tau_tableN hA hscan hS hp (by simpa using hsp) hH h

/-- **Every local path from a position of the region** keeps the table's facts, or the thread
is dead. -/
theorem rtg_table (hA : RulesFrame A) {ivs keys post spec V1 V2}
    (hscan : tabScan K ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → SegFreePc A pc)
    (hspec : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt keys post V1 V2 t → Tau K A L g t t1 →
      ((inIvs ivs t1.pc || evAtB K t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
        Machine.Dead (K := K) (A := A) (L := L) (g := g) t1)
    {u t' : TState} (hu : (inIvs ivs u.pc || evAtB K u.pc) = true)
    (hH : TabAt keys post V1 V2 u) (hr : Relation.ReflTransGen (Tau K A L g) u t') :
    ((inIvs ivs t'.pc || evAtB K t'.pc) = true ∧ TabAt keys post V1 V2 t') ∨
      Machine.Dead (K := K) (A := A) (L := L) (g := g) u := by
  induction hr with
  | refl => exact .inl ⟨hu, hH⟩
  | @tail b c hub hbc ih =>
    rcases ih with ⟨hb, hHb⟩ | hd
    · rcases Bool.or_eq_true_iff.mp hb with hb' | hb'
      · rcases tau_table hA hscan hS hspec hb' hHb hbc with h | h
        · exact .inl h
        · exact .inr (dead_of_rtg hub (Machine.dead_of_tau hbc h))
      · exact absurd hbc (no_tau_evAt hb')
    · exact .inr hd

/-- The conditions of `regionH` at one position, on the instruction there. -/
@[expose] def regionAt (tab : Nat → Option Havoc.Hook) (ivs : List (Nat × Nat)) (R : List Nat)
    (ins : Instr)
    (pc : Nat) : Bool :=
  (ins.guard.isNone || inIvs ivs (pc + 1)) &&
  (if ins.op.isLocal then
    R.all (fun r => !(writesRegs ins.op).contains r) &&
      (match ins.op with
        | .bra tgt _ => inIvs ivs tgt
        | .brx .. => false
        | _ => inIvs ivs (pc + 1))
  else true) &&
  (match tab pc with
    | none => true
    | some h => inIvs ivs h.stop && h.writes.all (!R.contains ·))

/-- A region of intervals with a hook table, checked in one pass over the code of each interval: a
guarded instruction may be skipped to the next position; a local instruction writes none of `R` and
continues inside (a jump's target, else the next position); a position that starts a segment lands
inside and clobbers none of `R`. -/
@[expose] def regionH (K : Kernel) (tab : Nat → Option Havoc.Hook) (ivs : List (Nat × Nat))
    (R : List Nat) :
    Bool :=
  ivs.all fun p => decide (p.1 + p.2 ≤ K.code.length) &&
    (((K.code.drop p.1).take p.2).zipIdx p.1).all fun x => regionAt tab ivs R x.1 x.2

/-- The segments of the assumptions are the table's. -/
@[expose] def HooksAny (A : List Assumption) (L : Launch) (g : Nat)
    (tab : Nat → Option Havoc.Hook) : Prop :=
  ∀ t a u, a ∈ A → a.segmentRule L g t = some (.ok u) →
    ∃ h, tab t.pc = some h ∧ u.pc = h.stop ∧ ∀ r, r ∉ h.writes → u.regs r = t.regs r

end PTX.Kernels.InklingRelDecode.Proof.PhaseFacts

end
end
