-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Kernels.FlashKdaFwd.Proof.Contracts
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Conversion_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.CarryLoad_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Producer_Loads
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Trace
public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Sites
public import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Kernels.FlashKdaFwd.Proof.Schedule.Defs
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Reach
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Values.TileClaim
public import Kernels.FlashKdaFwd.Proof.Values.TileAlgebra
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Conversion
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
public import Kernels.FlashKdaFwd.Proof.Ref.Source_Address
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad

open PTX.V5 (okPoll arrivesOn arrivals)

/-! # Progress obligations derived from the reference execution -/

section

public section

/-!
# The data half of "no undefined behaviour": what the value layers owe

A thread makes an undefined-behaviour event (`⟨pc, .ub f⟩`) when its instruction faults, and
its machine stops following it (`Frame.stateAt … = none`: a *dead* state) when an instruction
between two events faults; the next event of a thread in a dead state is undefined behaviour.
The reference layer (`Proof/Ref`) proves that no fault comes from the control side (addresses,
barrier operands, tensor maps). What is left is a short list of sites at which the outcome
depends on a data value: the bytes a load returns, the value a store writes, the operands of a
matrix instruction. `DataHalf` states, per family of such sites, exactly the fact that the
reference layer's control half of that phase is missing. `Direct.lean` proves from it, by
induction along each thread's trace, that every event of a thread is fired from a followed
state and is not undefined behaviour.

Words: a *followed state* of thread `g` at position `k` is the state `s` of its machine before
its `k`-th event (`Frame.stateAt (code L) X g k = some (some s)`); `s.site` is the event
instruction the machine is at. "The successor is followed" means that the machine has a state
before the thread's next position, `k + 1`.

**The site families** (the machine's sites, `Proof/Thread/Sites.lean`):

| family | sites | owed |
|---|---|---|
| conversion load | `.load (21 + j)`, `j < 10` | the successor is followed |
| conversion store | `.store j`, `j < 10` | the event is not undefined behaviour |
| carry load | `.load (31 + j)`, `j < 128` | the bytes read have a 32-bit value |
| matrix event | `MatrixSite` | the event is not undefined behaviour |
| tile data path | `TileSite` | the successor is followed |
| element read | `ElemReadSite` | the successor is followed |
| element store | `.store (10 + i)`, `i < 8` | the event is not undefined behaviour |
| final store | `.store (18 + j)`, `j < 128` | the event is not undefined behaviour |

At every other site of the kernel, and for the other half at these sites, the reference layer
needs nothing: a load event is a read whatever the data (a load faults on its address only);
after a store event that is not undefined behaviour the successor is a state; after a carry
load whose bytes have a value the successor is a state (the pointer arithmetic that follows is
control).

Each field is stated for one event at one followed state, so it also holds for executions in
which the thread stops in the middle of a family (a prefix of a run): the induction needs the
successor of the event at `k` whenever the thread has an event at `k + 1`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

/-- **The sites of the warp matrix events** of the tile loop of a compute thread: the second
event of an `ldmatrix` (after its row read), an `mma.sync`, a `movmatrix`, the first event of
an `stmatrix` (before its row write). The event fired there is a matrix event or undefined
behaviour. -/
@[expose]
def MatrixSite : Site → Prop
  | .matrixLoadMx _ _ | .warpMma _ | .matrixMove _ | .matrixStore _ => True
  | _ => False

/-- **The sites of the data path of the tile loop** of a compute thread: every event site
between the two polls and the named barrier of a tile. These are the matrix sites, the row
read of an `ldmatrix`, the row write of an `stmatrix`, and the eighteen scalar loads (two gate
logits, sixteen decay factors: the machine's load sites 159 to 176). -/
@[expose]
def TileSite : Site → Prop
  | .matrixLoad _ | .matrixLoadMx _ _ | .warpMma _ | .matrixMove _ | .matrixStore _
  | .matrixStoreWr _ _ => True
  | .load j => 159 ≤ j.val ∧ j.val ≤ 176
  | _ => False

/-- **The four element reads of the store leader's vector load** (instruction 3020, in the
store of a partial last tile): the machine's load site 177 and its three continuation sites,
which carry the values already read. -/
@[expose]
def ElemReadSite : Site → Prop
  | .load j => j.val = 177
  | .loadEl1 _ _ | .loadEl2 _ _ _ | .loadEl3 _ _ _ _ => True
  | _ => False

/-- **The data half of "no undefined-behaviour event"**, per family of sites at which the
outcome of an event depends on a data value, together with the operands of the warp-level
multiply-accumulate. Every field but the last is about one event `e` of a launched thread `g`
at a followed state `s` at a site of the family. -/
structure DataHalf (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  /-- **Conversion load** (`ld.b32` of the FP32 state buffer, instructions 400 to 598): the
  successor is followed, that is, the bytes read rebuild to a value that `cvt.rn.bf16.f32`
  narrows without a fault. -/
  convLoad : ∀ g k s e (j : Fin 10), g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → s.site = .load ⟨21 + j.val, by omega⟩ →
    X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s')
  /-- **Conversion store** (`st.shared.b16` into `state_acc`): the event is not undefined
  behaviour, that is, the narrowed value converts to 16 bits. -/
  convStore : ∀ g k s e (j : Fin 10), g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨j.val, by omega⟩ →
    X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩
  /-- **Carry load** (the 128 `ld.b32` of a compute thread, instructions 765 to 1400): when
  the event is a read, its bytes rebuild to a 32-bit value. (The event is a read whatever the
  data, and the successor then is a state: both are the reference layer's.) -/
  carryLoad : ∀ g k s (j : Fin 128) pc a bs, g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → s.site = .load ⟨31 + j.val, by omega⟩ →
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → ∃ v, ldVal .same 32 bs = .ok v
  /-- **Matrix event** of a compute thread: the event is not undefined behaviour, that is,
  the registers the lane contributes hold values of the kinds the instruction takes. -/
  matrixEv : ∀ g k s e, g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → MatrixSite s.site →
    X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩
  /-- **Data path of the tile loop** of a compute thread: the successor is followed, that is,
  the bytes a load returns decode, and the floating-point instructions up to the next event
  do not fault. -/
  tileNext : ∀ g k s e, g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → TileSite s.site →
    X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s')
  /-- **Element read** of the store leader's vector load: the successor is followed, that is,
  the four bytes rebuild to a 32-bit word, and after the fourth read the four words unpack
  into pairs of 16-bit halves. -/
  elemRead : ∀ g k s e, g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → ElemReadSite s.site →
    X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s')
  /-- **Element store** (`st.global.b16` of an output of a partial last tile, instructions
  3025 to 3032): the event is not undefined behaviour. -/
  elemStore : ∀ g k s e (i : Fin 8), g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨10 + i.val, by omega⟩ →
    X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩
  /-- **Final store** (the 128 `st.b32` of a compute thread into the FP32 state buffer,
  instructions 3132 to 3767): the event is not undefined behaviour, that is, the carry
  register holds a value that a 32-bit store can write. -/
  finalStore : ∀ g k s e (j : Fin 128), g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨18 + j.val, by omega⟩ →
    X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩
  /-- **`DirectFacts.mmaOperands`**, verbatim: in every instance of a warp-level
  multiply-accumulate the instruction is the bf16 `m16n8k16` form and the registers the lanes
  contribute hold real matrices. -/
  mmaOperands : ∀ w n pc s parts, laneOf L w = 0 →
    WarpMatrix.WarpInstance X w n pc (.mma s) parts →
    s = WarpMatrix.mma16 ∧ ∃ ra rb rc a b c, WarpMatrix.Operands ra rb rc a b c ∧
      ∀ l < 32, parts l = WarpMatrix.mmaParts ra rb rc l

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The chain: the phases of a thread's run, joined

The reference layer describes the run of a thread phase by phase: the startup (instructions 0
to 386), the conversion loop (387 to 621), the carry loads (622 to 1401), one of the three tile
loops by the thread's role (the compute threads' 2106 to 2944, the load warp's 1403 to 2105,
the store warp's 2945 to 3112; all three start at the `bar.sync 0` of instruction 1402 and end
before the one of instruction 3113), and the epilogue (3113 to 3835). This file joins the seven
theorems into one, in the vocabulary of `Ref/Chain.lean`.

**Words.** A *followed state* of thread `g` at position `k` is the state `s` of the thread's
machine before the thread's `k`-th event (`At (code L) X g k s`); position `(X.tr g).length` is
the state after the thread's last event. A *phase* (`Ref.Phase`) is an entry condition
`In k s`, an invariant `Inv k0 k s` (`k0` is the *entry index*: the position at which the entry
condition held) and an exit condition `Out k0 k s`. The *role* of a thread is decided by its
index `tid g` in its thread block: a *compute thread* has `tid g < 128`, the *load warp* is
`warp g = 4` and the *store warp* is `warp g = 5`. A *ledger* is a phase's count of the thread's
earlier events by class. *Undefined behaviour* is an event of kind `.ub`; it is a thread's last
event.

## The generic part

* `NoUb X g k`: none of the first `k` events of thread `g` is undefined behaviour. It holds at
  every position before an event (`noUb_of_lt`), so it is a condition on the state after the
  thread's last event only: that last event is not undefined behaviour.
* `Phase.Runs` is `Phase.Traces` of `Ref/Chain.lean` without the hypothesis that an event
  follows the state (`k ≤ (X.tr g).length` in place of `k < …`): it also speaks of the state
  after the thread's last event, which is the state the progress argument looks at.
* `Runs.of_step` turns a phase's step lemma ("from a followed state with the invariant, the
  successor state has the invariant or is the exit") into `Runs`. Some phases prove their step
  only for an event that is not undefined behaviour (an undefined-behaviour event at one of
  their sites is in no class of the ledger, so the ledger of the successor position is wrong):
  `Runs.of_step_noUb` gives `Runs` for the *guarded* phase `Φ.guard W X`, whose invariant is
  `W k0 k s ∧ (NoUb X g k → Φ.Inv k0 k s)` for a *weak invariant* `W` that every successor of
  a state of the invariant has, whatever the event.
* `Runs.first`, `Runs.seq`, `Runs.run` are the three lemmas of `Ref/Chain.lean` for `Runs`.
* `Phase.after Φ H X` is the phase `Φ` entered with a *history* `H` (a fact about the entry
  position and state that the earlier phases proved): its entry condition is `H`, and its exit
  condition keeps `H` at the entry index. This is how the exit of a phase carries what the
  phases before it proved, which the link lemmas at the site `bar_5` need.

## The phases

| phase | `Phase` | `Runs` | from |
|---|---|---|---|
| startup | `startupPhase` | `startup_runs` | `Startup.startup_invE_le` |
| conversion | `Conversion.phase` | `conversion_runs` | `Conversion.inv_step` |
| carry loads | `CarryLoad.phase` | `carryLoad_runs` | `CarryLoad.inv_next` |
| compute loop | `Compute.phase` | `compute_runs` | `Compute.good` |
| load loop | `producerPhase` | `producer_runs` | `Producer.inv_step` |
| store loop | `storePhase` | `store_runs` | `Store.inv_step`, `Store.step_at` |
| epilogue | `epiloguePhase` | `epilogue_runs` | `Epilogue.epilogue_weak`, `inv_step` |

The Store phase and the epilogue are the two phases with a guarded invariant. Their weak
invariants, which hold at every followed state: `StoreWeak` (the state is at a position of the
Store phase with the position's registers, or it is the phase's exit state) and
`Epilogue.InvW` (position, registers, ordinal, number of `bar.sync 0`).

## The history records

`StartupDone`, `ConversionDone`, `CarryLoadDone`, `TileDone` (`… P L X g j s`): the thread
left the named phase at position `j` in the followed state `s`, with the phase's exit
condition there, the invariant of the phase at every position from its entry up to `j`, and
the record of the phase before at the entry. Each is the entry condition of the next phase in
the chain, so a state in a phase comes with everything the earlier phases proved (counts of
events that the current phase does not make are known at these exits).

## The links

"The exit of a phase gives the entry of the next at the same followed state": startup to
conversion and conversion to carry loads are the definitions (`Conversion.In` is
`Startup.Out`, `CarryLoad.In` is `Conversion.Out`); carry loads to the three tile loops are
`compute_in`, `producer_entered`, `store_in` below, which are the lemmas of the same names of
`Ref/CarryLoad/Links.lean` applied to the history `CarryLoadDone` (they need the first exit of
the startup: the counts per mbarrier are known there); the three tile loops to the epilogue
are `Epilogue.in_of_compute`, `in_of_producer`, `in_of_store` (`Ref/Epilogue/Links.lean`).

## The chain

`chain P L X g T` for a tile-loop phase `T`: startup, conversion, carry loads, `T`, epilogue,
each entered at the FIRST exit of the one before it (`Phase.first`) with the history record of
that exit (`Phase.after`); `chain_runs` is its theorem. `computeChain`, `loadChain`,
`storeChain` are the three instances and `compute_chain`, `load_chain`, `store_chain` their
theorems. `Stage.lean` reads them as one case principle.

## Hypotheses

Everything here is proved from the precondition `Pre P L mem0`, consistency of the execution
and `g < L.threads` (the machine's soundness is `Thread.sound`); no phase's premise is left.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX

/-! ### A phase's theorem at every followed state -/

section Generic
variable {K : Kernel} {A : List Assumption} {L : Launch} {C : (g : Nat) → PCC.Code K A L g}
  {X : Execution} {g : Nat}

/-- **None of the first `k` events of thread `g` is undefined behaviour.** -/
@[expose]
def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ i < k, ∀ pc f, X.get (g, i) ≠ some ⟨pc, .ub f⟩

theorem NoUb.mono {j k : Nat} (h : NoUb X g k) (hjk : j ≤ k) : NoUb X g j :=
  fun i hi => h i (by omega)

/-- An undefined-behaviour event is a thread's last: none precedes a position that an event
follows. -/
theorem noUb_of_lt {mem0 : Mem0} (hX : Consistent L K A mem0 X) {k : Nat}
    (hk : k < (X.tr g).length) : NoUb X g k := by
  intro i hi pc f he
  obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k]? = some e' := ⟨_, List.getElem?_eq_getElem hk⟩
  have := Ref.le_ub_index hX he he'
  omega

/-- An execution without undefined behaviour has none before any position. -/
theorem noUb_of_not_hasUb (h : ¬ HasUb X) (k : Nat) : NoUb X g k :=
  fun i _ pc f he => h ⟨(g, i), pc, f, he⟩

/-- **The theorem of a phase at every followed state**, the one after the thread's last event
included: from the entry condition at a followed state at `k0`, every later followed state
satisfies the invariant, or the exit condition held at a followed state between the entry and
it. -/
@[expose]
def _root_.PTX.V5.Phase.Runs (Φ : Phase C g) (X : Execution) : Prop :=
  ∀ k0 s0 k s, At C X g k0 s0 → Φ.In k0 s0 → k0 ≤ k → k ≤ (X.tr g).length → At C X g k s →
    Φ.Inv k0 k s ∨ ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1

/-- The form of `Lemmas/V5/Phase.lean` (states before an event) is a special case. -/
theorem _root_.PTX.V5.Phase.Runs.traces {Φ : Phase C g} (h : Φ.Runs X) : Φ.Traces X :=
  fun k0 s0 k s h0 hin hk0 hk hs => by
    rcases h k0 s0 k s (at_iff.mp h0) hin hk0 hk.le (at_iff.mp hs) with
      hi | ⟨j, s1, h1, h2, h3, h4⟩
    · exact .inl hi
    · exact .inr ⟨j, s1, h1, h2, at_iff.mpr h3, h4⟩

/-- **A phase whose invariant is asked only when no undefined-behaviour event precedes the
position**, with a *weak invariant* `W` that holds at every position. Before an event the guard
holds (`noUb_of_lt`); at the state after the thread's last event it says that this event is not
undefined behaviour. -/
@[expose]
def _root_.PTX.V5.Phase.guard (Φ : Phase C g) (W : Nat → Nat → (C g).D → Prop) (X : Execution) :
    Phase C g where
  In := Φ.In
  Inv k0 k s := W k0 k s ∧ (NoUb X g k → Φ.Inv k0 k s)
  Out := Φ.Out

/-- **From a step lemma for defined events to the theorem of the guarded phase.** If the
entry condition gives the invariant at the entry, from a followed state with the invariant the
successor state along an event that is not undefined behaviour has the invariant or the exit
condition, and along any event it has the weak invariant, then the guarded phase runs. (`hlt`:
no undefined-behaviour event precedes an event; `noUb_of_lt`.) -/
theorem _root_.PTX.V5.Phase.Runs.of_step_noUb {Φ : Phase C g} {W : Nat → Nat → (C g).D → Prop}
    (hlt : ∀ k, k < (X.tr g).length → NoUb X g k)
    (hentry : ∀ k0 s0, At C X g k0 s0 → Φ.In k0 s0 → Φ.Inv k0 k0 s0)
    (hW : ∀ k0 k s, Φ.Inv k0 k s → W k0 k s)
    (hstep : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (∀ pc f, e ≠ ⟨pc, .ub f⟩) → (C g).next s e = some (some s') →
      Φ.Inv k0 (k + 1) s' ∨ Φ.Out k0 (k + 1) s')
    (hweak : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (C g).next s e = some (some s') → W k0 (k + 1) s') :
    (Φ.guard W X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  induction k, hk0 using Nat.le_induction generalizing s with
  | base =>
    obtain rfl : s0 = s := Option.some.inj (Option.some.inj (h0.symm.trans hs))
    exact .inl ⟨hW _ _ _ (hentry k0 s0 h0 hin), fun _ => hentry k0 s0 h0 hin⟩
  | succ k hk0 ih =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s1, hs1⟩ := followed_of_le hs (Nat.le_succ k)
    rcases ih s1 (by omega) hs1 with hI | ⟨j, s2, h1, h2, h3, h4⟩
    · have hI1 := hI.2 (hlt k (by omega))
      have hn : (C g).next s1 e = some (some s) := by
        have h := hs
        rw [At, Frame.stateAt_succ he, hs1] at h
        exact h
      by_cases hub : NoUb X g (k + 1)
      · have hne : ∀ pc f, e ≠ ⟨pc, .ub f⟩ :=
          fun pc f h => hub k (Nat.lt_succ_self k) pc f (h ▸ he)
        rcases hstep k0 k e s1 s hk0 he hs1 hI1 hne hn with h | h
        · exact .inl ⟨hW _ _ _ h, fun _ => h⟩
        · exact .inr ⟨k + 1, s, by omega, le_rfl, hs, h⟩
      · exact .inl ⟨hweak k0 k e s1 s hk0 he hs1 hI1 hn, fun h => absurd h hub⟩
    · exact .inr ⟨j, s2, h1, by omega, h3, h4⟩

/-- **From a step lemma for every event to the theorem of a phase.** -/
theorem _root_.PTX.V5.Phase.Runs.of_step {Φ : Phase C g}
    (hentry : ∀ k0 s0, At C X g k0 s0 → Φ.In k0 s0 → Φ.Inv k0 k0 s0)
    (hstep : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (C g).next s e = some (some s') → Φ.Inv k0 (k + 1) s' ∨ Φ.Out k0 (k + 1) s') :
    Φ.Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  induction k, hk0 using Nat.le_induction generalizing s with
  | base =>
    obtain rfl : s0 = s := Option.some.inj (Option.some.inj (h0.symm.trans hs))
    exact .inl (hentry k0 s0 h0 hin)
  | succ k hk0 ih =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s1, hs1⟩ := followed_of_le hs (Nat.le_succ k)
    rcases ih s1 (by omega) hs1 with hI | ⟨j, s2, h1, h2, h3, h4⟩
    · have hn : (C g).next s1 e = some (some s) := by
        have h := hs
        rw [At, Frame.stateAt_succ he, hs1] at h
        exact h
      rcases hstep k0 k e s1 s hk0 he hs1 hI hn with h | h
      · exact .inl h
      · exact .inr ⟨k + 1, s, by omega, le_rfl, hs, h⟩
    · exact .inr ⟨j, s2, h1, by omega, h3, h4⟩

open Classical in
/-- A phase leaves through a first exit (`Phase.Traces.first` for `Runs`). -/
theorem _root_.PTX.V5.Phase.Runs.first {Φ : Phase C g} (h : Φ.Runs X) : (Φ.first X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases h k0 s0 k s h0 hin hk0 hk hs with hi | hex
  · exact .inl hi
  · have hex' : ∃ j, k0 ≤ j ∧ j ≤ k ∧ ∃ s1, At C X g j s1 ∧ Φ.Out k0 j s1 := by
      obtain ⟨j, s1, h1, h2, h3, h4⟩ := hex
      exact ⟨j, h1, h2, s1, h3, h4⟩
    obtain ⟨h1, h2, s1, h3, h4⟩ := Nat.find_spec hex'
    refine .inr ⟨Nat.find hex', s1, h1, h2, h3, h4, fun i si hi1 hi2 hsi => ?_⟩
    rcases h k0 s0 i si h0 hin hi1 (by omega) (at_iff.mp hsi) with hi | ⟨j', s', h1', h2', h3', h4'⟩
    · exact hi
    · exact absurd (Nat.find_min' hex' ⟨h1', by omega, s', h3', h4'⟩) (by omega)

/-- Joining two phases (`Phase.Traces.seq` for `Runs`). -/
theorem _root_.PTX.V5.Phase.Runs.seq {Φ Ψ : Phase C g} (hΦ : Φ.Runs X) (hΨ : Ψ.Runs X)
    (hlink : ∀ k0 j s1, At C X g j s1 → Φ.Out k0 j s1 → Ψ.In j s1) : (Φ.seq Ψ X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases hΦ k0 s0 k s h0 hin hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl (.inl hi)
  · have hin2 := hlink k0 j s1 h3 h4
    rcases hΨ j s1 k s h3 hin2 h2 hk hs with hi | ⟨j2, s2, h5, h6, h7, h8⟩
    · exact .inl (.inr ⟨j, s1, h1, h2, at_iff.mpr h3, h4, hin2, hi⟩)
    · exact .inr ⟨j2, s2, by omega, h6, h7, j, s1, h1, h5, at_iff.mpr h3, h4, hin2, h8⟩

/-- The whole run (`Phase.Traces.run` for `Runs`): a chain whose entry condition holds of the
initial state gives, at every followed state, the invariant of the chain with entry index 0 or
an exit of the chain at an earlier position. -/
theorem _root_.PTX.V5.Phase.Runs.run {Φ : Phase C g} (h : Φ.Runs X) (hin : Φ.In 0 (C g).init)
    {k : Nat} {s : (C g).D} (hk : k ≤ (X.tr g).length) (hs : At C X g k s) :
    Φ.Inv 0 k s ∨ ∃ j s1, j ≤ k ∧ At C X g j s1 ∧ Φ.Out 0 j s1 := by
  rcases h 0 _ k s at_zero hin (Nat.zero_le _) hk hs with hi | ⟨j, s1, -, h2, h3, h4⟩
  · exact .inl hi
  · exact .inr ⟨j, s1, h2, h3, h4⟩

/-- **A phase entered with a history**: the entry condition is the history `H` (a fact about
the entry position and state), and the exit condition keeps it at the entry index, together
with the order of the two positions and that the exit position is in the trace. -/
@[expose]
def _root_.PTX.V5.Phase.after (Φ : Phase C g) (H : Nat → (C g).D → Prop) (X : Execution) :
    Phase C g where
  In := H
  Inv := Φ.Inv
  Out k0 j s := (∃ s0, At C X g k0 s0 ∧ H k0 s0) ∧ k0 ≤ j ∧ j ≤ (X.tr g).length ∧ Φ.Out k0 j s

/-- A phase that runs also runs when entered with a history that gives its entry condition. -/
theorem _root_.PTX.V5.Phase.Runs.after {Φ : Phase C g} {H : Nat → (C g).D → Prop}
    (h : Φ.Runs X) (hH : ∀ k s, At C X g k s → H k s → Φ.In k s) : (Φ.after H X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases h k0 s0 k s h0 (hH k0 s0 h0 hin) hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl hi
  · exact .inr ⟨j, s1, h1, h2, h3, ⟨s0, h0, hin⟩, h1, by omega, h4⟩

end Generic

namespace Assembly
open PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### The history records -/

/-- **The thread left the startup phase at position `j` in the followed state `s`**: the exit
condition holds there (`Startup.OutE`: the exit state at the proxy fence of instruction 387,
the exit ledger, the count of shuffles and elections), and the invariant held at every
position before. -/
structure StartupDone (P : Params) (L : Launch) (X : Execution) (g j : Nat) (s : D) : Prop where
  /-- The state at the exit is followed. -/
  state : At (code L) X g j s
  /-- The exit condition, with the count of warp collectives. -/
  out : Startup.OutE P X g j s
  /-- Every earlier followed state is in the phase. -/
  before : ∀ i si, i < j → At (code L) X g i si → Startup.InvE P X g i si

/-- The entry condition of the Conversion phase at the startup's exit. -/
theorem StartupDone.conversion_in {j : Nat} {s : D} (h : StartupDone P L X g j s) :
    Conversion.In P X g j s := h.out.1

/-- The startup's exit in the form its counting lemmas take (`Startup/Counts.lean`). -/
theorem StartupDone.firstOut {j : Nat} {s : D} (h : StartupDone P L X g j s) :
    Startup.FirstOut P L X g j :=
  ⟨s, h.state, h.out.1, fun i hi si hσ => (h.before i si hi hσ).inv⟩

/-- **The thread left the Conversion phase at position `j` in the followed state `s`**: it
entered at the startup's exit, `Conversion.len g` events earlier, the invariant held at every
position in between, and the exit condition holds at `j` (the state after the transition of
the `bar.sync 0` at instruction 621, with five `bar.sync 0` in the ledger). -/
structure ConversionDone (P : Params) (L : Launch) (X : Execution) (g j : Nat) (s : D) :
    Prop where
  /-- The entry: the startup's exit, and the invariant from there to the exit. -/
  entry : ∃ j0 s0, StartupDone P L X g j0 s0 ∧ j = j0 + Conversion.len g ∧
    ∀ i si, j0 ≤ i → i < j → At (code L) X g i si → Conversion.Inv P X g j0 i si
  /-- The state at the exit is followed. -/
  state : At (code L) X g j s
  /-- The exit condition. -/
  out : Conversion.Out P X g j s

/-- The entry condition of the CarryLoad phase at the Conversion's exit. -/
theorem ConversionDone.carryLoad_in {j : Nat} {s : D} (h : ConversionDone P L X g j s) :
    CarryLoad.In P X g j s := h.out

/-- **The thread left the CarryLoad phase at position `j` in the followed state `s`**: it
entered at the Conversion's exit, `CarryLoad.len g` events earlier, the invariant held at
every position in between, and the exit condition holds at `j` (the state at `bar_5`,
instruction 1402, before its event; the event before is the proxy fence of 1401). -/
structure CarryLoadDone (P : Params) (L : Launch) (X : Execution) (g j : Nat) (s : D) :
    Prop where
  /-- The entry: the Conversion's exit, and the invariant from there to the exit. -/
  entry : ∃ j0 s0, ConversionDone P L X g j0 s0 ∧ j = j0 + CarryLoad.len g ∧
    ∀ i si, j0 ≤ i → i < j → At (code L) X g i si → CarryLoad.Inv P X g j0 i si
  /-- The state at the exit is followed. -/
  state : At (code L) X g j s
  /-- The exit condition. -/
  out : CarryLoad.Out P X g j s

/-- **The thread left the tile loop of its role at position `j` in the followed state `s`**
(the state at `bar_7`, instruction 3113, before its event): it entered at the CarryLoad's exit
`j0`, and by its role the entry condition of its tile loop held there, the exit condition holds
at `j`, and the loop's invariant held at every position in between. `into` is the entry
condition of the epilogue. -/
structure TileDone (P : Params) (L : Launch) (X : Execution) (g j : Nat) (s : D) : Prop where
  /-- The entry and the passage through the tile loop, by role. -/
  entry : ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ j ∧
    ((tid g < 128 ∧ Compute.In P L X g j0 s0 ∧ Compute.Out P L X g j0 j s ∧
        ∀ i si, j0 ≤ i → i < j → At (code L) X g i si → Compute.Inv P L X g j0 i si) ∨
     (warp g = 4 ∧ Producer.Entered P L X g j0 ∧ Producer.Out P L X g j s ∧
        ∀ i si, j0 ≤ i → i < j → At (code L) X g i si → Producer.Inv P L X g i si) ∨
     (warp g = 5 ∧ Store.In P X g j0 s0 ∧ Store.Out P X g j s ∧
        ∀ i si, j0 ≤ i → i < j → At (code L) X g i si → Store.Inv P X g i si))
  /-- The state at the exit is followed. -/
  state : At (code L) X g j s
  /-- The entry condition of the epilogue. -/
  into : Epilogue.In P X g j s

/-! ### The seven phases -/

/-- **The startup phase** in the form of `Ref/Chain.lean`: it is entered at position 0 only (the
initial state, which the exit condition records); its invariant and exit condition are the
extended ones of `Startup/Trace.lean` (`InvE`, `OutE`: with the count of the thread's shuffles
and elections). -/
@[expose]
def startupPhase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g where
  In k _ := k = 0
  Inv _ k s := Startup.InvE P X g k s
  Out k0 k s := k0 = 0 ∧ Startup.OutE P X g k s

/-- **The Producer phase** (the tile loop of the load warp) in the form of `Ref/Chain.lean`.
The entry condition is `Producer.Entered` (the entry state, the entry ledger and one
successful poll of the state mbarrier); the invariant keeps it at the entry index, because the
phase's exports take it. -/
@[expose]
def producerPhase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g where
  In k _ := Producer.Entered P L X g k
  Inv k0 k s := Producer.Entered P L X g k0 ∧ Producer.Inv P L X g k s
  Out _ k s := Producer.Out P L X g k s

/-- **The weak invariant of the Store phase**: the state is at a position of the phase with
the position's register facts, or it is the phase's exit state (at `bar_7`). It says nothing
about the ledger. -/
@[expose]
def StoreWeak (P : Params) (g : Nat) (s : D) : Prop :=
  (∃ pos, Store.RefAt P g pos s) ∨ Store.Exit P g s

/-- **The Store phase** (the tile loop of the store warp) in the form of `Ref/Chain.lean`, at
every followed state: the weak invariant `StoreWeak` always, and the invariant `Store.Inv`
when no undefined-behaviour event precedes the position. -/
@[expose]
def storePhase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g :=
  (Store.phase P L X g).guard (fun _ _ s => StoreWeak P g s) X

/-- **The epilogue** in the form of `Ref/Chain.lean`, at every followed state: the weak
invariant `Epilogue.InvW` always, and the full invariant `Epilogue.Inv` when no
undefined-behaviour event precedes the position. It has no exit: the phase ends with the
thread's `ret`. -/
@[expose]
def epiloguePhase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g where
  In := Epilogue.In P X g
  Inv k0 k s := Epilogue.InvW P X g k0 k s ∧ (NoUb X g k → Epilogue.Inv P L X g k0 k s)
  Out _ _ _ := False

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The startup phase runs**: `Startup.startup_invE_le`. -/
theorem startup_runs : (startupPhase P L X g).Runs X := by
  intro k0 s0 k s _ hin hk0 hk hs
  have h00 : k0 = 0 := hin
  rcases Startup.startup_invE_le hpre hX hg hk hs with h | ⟨j, hj, s1, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨j, s1, by omega, hj, h1, h00, h2⟩

/-- **The Conversion phase runs**: its entry is the fence position, and `Conversion.inv_step`
is its step. -/
theorem conversion_runs : (Conversion.phase P L X g).Runs X := by
  refine PTX.V5.Phase.Runs.of_step (fun k0 s0 _ hin => ?_) fun k0 k e s s' _ he hσ hI hn => ?_
  · exact ⟨.fence, Conversion.entry_at hin.1, hin.2, rfl, trivial⟩
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    exact Conversion.inv_step hpre hg he hI hat hc hf hn

/-- **The CarryLoad phase runs**: `CarryLoad.inv_next` is its step. -/
theorem carryLoad_runs : (CarryLoad.phase P L X g).Runs X := by
  refine PTX.V5.Phase.Runs.of_step (fun k0 s0 _ hin => ?_) fun k0 k e s s' _ he hσ hI hn => ?_
  · obtain ⟨pos0, hr0, hd0⟩ := CarryLoad.entry_at hin.1
    exact ⟨pos0, hr0, hin.2, by omega⟩
  · exact CarryLoad.inv_next hpre hX hg he hσ hI hn

/-- **The Compute phase runs**: `Compute.good` is its step. -/
theorem compute_runs : (Compute.phase P L X g).Runs X := by
  refine PTX.V5.Phase.Runs.of_step (fun k0 s0 _ hin => Compute.inv_entry hin)
    fun k0 k e s s' _ he hσ hI hn => ?_
  obtain ⟨pos, hR, hled, hjk, hcnt⟩ := hI
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  rcases Compute.good hpre hg hR hat hc hf hn with ⟨pos', hR', hl, hi⟩ | ⟨hx, hl, hi⟩
  · exact .inl ⟨pos', hR', by rw [Compute.ledOf_succ he, hled, hl], by omega,
      by rw [Compute.counted_succ hjk he, hcnt, hi]⟩
  · exact .inr ⟨hx, by rw [Compute.ledOf_succ he, hled, hl], by omega,
      by rw [Compute.counted_succ hjk he, hcnt, hi]⟩

/-- **The Producer phase runs**, for a thread of the load warp: `Producer.inv_step` is its
step. -/
theorem producer_runs (hw : warp g = 4) : (producerPhase P L X g).Runs X := by
  refine PTX.V5.Phase.Runs.of_step (fun k0 s0 h0 hen => ?_) fun k0 k e s s' _ he hσ hI hn => ?_
  · obtain ⟨s1, h1, hE⟩ := (id hen : Producer.Entered P L X g k0).state
    obtain rfl : s1 = s0 := Option.some.inj (Option.some.inj (h1.symm.trans h0))
    exact ⟨hen, .entry,
      ⟨hE.site, hE.tid, hE.p85, hE.p86, hE.p87, hE.p88, hE.scan, hE.elected⟩,
      (id hen : Producer.Entered P L X g k0).led⟩
  · rcases Producer.inv_step hpre hX hg hw he hσ hI.2 hn with h | h
    · exact .inl ⟨hI.1, h⟩
    · exact .inr h

/-- **The Store phase runs**: `Store.inv_step` is its step, for an event that is not undefined
behaviour; `Store.step_at` gives the weak invariant of the successor for every event. -/
theorem store_runs : (storePhase P L X g).Runs X := by
  refine PTX.V5.Phase.Runs.of_step_noUb (fun k hk => noUb_of_lt hX hk) (fun k0 s0 _ hin => hin.inv)
    (fun _ _ s hI => ?_) (fun k0 k e s s' _ he hσ hI hub hn => ?_)
    fun k0 k e s s' _ he hσ hI hn => ?_
  · obtain ⟨pos, hr, -⟩ := hI
    exact .inl ⟨pos, hr⟩
  · exact Store.inv_step hpre hX hg he hσ hI hub hn
  · obtain ⟨pos, hr, -⟩ := hI
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = pos.site := hr.site
    rcases Store.step_at hpre hg pos hr hn with ⟨pos', h1, -⟩ | ⟨-, h1, -⟩
    · exact .inl ⟨pos', h1⟩
    · exact .inr h1

/-- **The epilogue runs**: the weak invariant at every followed state
(`Epilogue.epilogue_weak`), and the full one where no undefined-behaviour event precedes
(`Epilogue.inv_step`). -/
theorem epilogue_runs : (epiloguePhase P L X g).Runs X := by
  have hfull : ((Epilogue.phase P L X g).guard (fun _ _ _ => True) X).Runs X :=
    PTX.V5.Phase.Runs.of_step_noUb (fun k hk => noUb_of_lt hX hk) (fun k0 s0 _ hin => hin.inv)
      (fun _ _ _ _ => trivial)
      (fun k0 k e s s' _ he hσ hI hub hn =>
        .inl (Epilogue.inv_step hpre hX hg he hσ hI hub hn))
      fun _ _ _ _ _ _ _ _ _ _ => trivial
  intro k0 s0 k s h0 hin hk0 hk hs
  refine .inl ⟨Epilogue.epilogue_weak hpre hX hg h0 hin hk0 hk hs, ?_⟩
  rcases hfull k0 s0 k s h0 hin hk0 hk hs with h | ⟨_, _, _, _, _, h⟩
  · exact h.2
  · exact h.elim

end

/-! ### The links at the site `bar_5`: the CarryLoad's exit is the entry of a tile loop -/

/-- The history at the CarryLoad's exit in the form the links of `Ref/CarryLoad/Links.lean`
take: the first exit of the startup at `j0`, the Conversion's exit at `k1`, and the exit
condition of the CarryLoad phase entered at `k1`. -/
theorem CarryLoadDone.entered {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) :
    ∃ j0 k1, CarryLoad.Entered P L X g j0 k1 ∧ (CarryLoad.phase P L X g).Out k1 j s := by
  obtain ⟨k1, s1, hc, hlen, -⟩ := h.entry
  obtain ⟨j0, s0, hs, hlen1, -⟩ := hc.entry
  exact ⟨j0, k1, ⟨hs.firstOut, hlen1, s1, hc.state, hc.out⟩, hlen, h.out⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- The exit of the CarryLoad phase is the entry of the Compute phase, for a compute
thread. -/
theorem compute_in (hr : tid g < 128) {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) :
    Compute.In P L X g j s := by
  obtain ⟨j0, k1, hen, hout⟩ := h.entered
  exact CarryLoad.compute_in hpre hX hg hen hr h.state hout

/-- The exit of the CarryLoad phase is the entry of the Producer phase, for a thread of the
load warp. -/
theorem producer_entered (hr : warp g = 4) {j : Nat} {s : D}
    (h : CarryLoadDone P L X g j s) : Producer.Entered P L X g j := by
  obtain ⟨j0, k1, hen, hout⟩ := h.entered
  exact CarryLoad.producer_entered hpre hX hg hen hr h.state hout

/-- The exit of the CarryLoad phase is the entry of the Store phase, for a thread of the
store warp. -/
theorem store_in (hr : warp g = 5) {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) :
    Store.In P X g j s := by
  obtain ⟨j0, k1, hen, hout⟩ := h.entered
  exact CarryLoad.store_in hpre hX hg hen hr h.state hout

end

/-! ### The chain -/

/-- **The chain of the run of thread `g`** whose tile-loop phase is `T`: startup, conversion,
carry loads, `T`, epilogue, each entered at the first exit of the one before, with the history
record of that exit as its entry condition. -/
@[expose]
def chain (P : Params) (L : Launch) (X : Execution) (g : Nat) (T : Phase (code L) g) :
    Phase (code L) g :=
  ((startupPhase P L X g).first X).seq
    ((((Conversion.phase P L X g).after (StartupDone P L X g) X).first X).seq
      ((((CarryLoad.phase P L X g).after (ConversionDone P L X g) X).first X).seq
        (((T.after (CarryLoadDone P L X g) X).first X).seq
          ((epiloguePhase P L X g).after (TileDone P L X g) X) X) X) X) X

/-- **The chain runs**, for a tile-loop phase `T` that runs, whose entry condition the history
at the CarryLoad's exit gives (`hin`) and whose first exit gives the history record `TileDone`
(`hout`: the role's part of it). -/
theorem chain_runs (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {T : Phase (code L) g} (hT : T.Runs X)
    (hin : ∀ j s, CarryLoadDone P L X g j s → T.In j s)
    (hout : ∀ k0 s0 j s, CarryLoadDone P L X g k0 s0 → k0 ≤ j → j ≤ (X.tr g).length →
      At (code L) X g j s → T.Out k0 j s →
      (∀ i si, k0 ≤ i → i < j → At (code L) X g i si → T.Inv k0 i si) →
      TileDone P L X g j s) :
    (chain P L X g T).Runs X := by
  refine (startup_runs hpre hX hg).first.seq
    (((conversion_runs hpre hX hg).after fun _ _ _ h => h.conversion_in).first.seq
      (((carryLoad_runs hpre hX hg).after fun _ _ _ h => h.carryLoad_in).first.seq
        (((hT.after fun j s _ h => hin j s h).first.seq
            ((epilogue_runs hpre hX hg).after fun _ _ _ h => h.into) ?_) ) ?_) ?_) ?_
  · rintro k0 j s hs ⟨⟨⟨s0, -, hH⟩, hk0, hj, ho⟩, hb⟩
    exact hout k0 s0 j s hH hk0 hj hs ho (fun i si hki hij hi => hb i si hki hij (at_iff.mpr hi))
  · rintro k0 j s hs ⟨⟨⟨s0, -, hH⟩, -, -, hlen, ho⟩, hb⟩
    exact ⟨⟨k0, s0, hH, hlen, fun i si hki hij hi => hb i si hki hij (at_iff.mpr hi)⟩, hs, ho⟩
  · rintro k0 j s hs ⟨⟨⟨s0, -, hH⟩, -, -, hlen, ho⟩, hb⟩
    exact ⟨⟨k0, s0, hH, hlen, fun i si hki hij hi => hb i si hki hij (at_iff.mpr hi)⟩, hs, ho⟩
  · rintro k0 j s hs ⟨⟨rfl, ho⟩, hb⟩
    exact ⟨hs, ho, fun i si hi hσ => hb i si (Nat.zero_le _) hi (at_iff.mpr hσ)⟩

/-- The chain of a compute thread. -/
abbrev computeChain (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g :=
  chain P L X g (Compute.phase P L X g)

/-- The chain of a thread of the load warp. -/
abbrev loadChain (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g :=
  chain P L X g (producerPhase P L X g)

/-- The chain of a thread of the store warp. -/
abbrev storeChain (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g :=
  chain P L X g (storePhase P L X g)

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The chain of a compute thread runs.** -/
theorem compute_chain (hr : tid g < 128) : (computeChain P L X g).Runs X :=
  chain_runs hpre hX hg (compute_runs hpre hX hg) (fun _ _ h => compute_in hpre hX hg hr h)
    fun k0 s0 _ _ hH hk0 _ hs ho hb =>
      ⟨⟨k0, s0, hH, hk0, .inl ⟨hr, compute_in hpre hX hg hr hH, ho, hb⟩⟩, hs,
        Epilogue.in_of_compute ho⟩

/-- **The chain of a thread of the load warp runs.** -/
theorem load_chain (hr : warp g = 4) : (loadChain P L X g).Runs X :=
  chain_runs hpre hX hg (producer_runs hpre hX hg hr)
    (fun _ _ h => producer_entered hpre hX hg hr h)
    fun k0 s0 _ _ hH hk0 _ hs ho hb =>
      ⟨⟨k0, s0, hH, hk0, .inr (.inl ⟨hr, producer_entered hpre hX hg hr hH, ho,
        fun i si h1 h2 h3 => (hb i si h1 h2 h3).2⟩)⟩, hs, Epilogue.in_of_producer hr ho⟩

/-- **The chain of a thread of the store warp runs.** -/
theorem store_chain (hr : warp g = 5) : (storeChain P L X g).Runs X :=
  chain_runs hpre hX hg (store_runs hpre hX hg) (fun _ _ h => store_in hpre hX hg hr h)
    fun k0 s0 _ _ hH hk0 hj hs ho hb =>
      ⟨⟨k0, s0, hH, hk0, .inr (.inr ⟨hr, store_in hpre hX hg hr hH, ho,
        fun i si h1 h2 h3 => (hb i si h1 h2 h3).2 (noUb_of_lt hX (by omega))⟩)⟩, hs,
        Epilogue.in_of_store ho⟩

end

end

end Assembly

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end

public section

/-!
# The case principle: which phase a followed state of a thread is in

`Stage P L X g k s` says which of the seven phases the followed state `s` of thread `g` at
position `k` is in (the state before the thread's `k`-th event; `k = (X.tr g).length` is the
state after its last event), with what that phase's exported theorems take as hypotheses.
`stage` proves it for every followed state of a launched thread of a consistent execution:

    theorem stage (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
        (hg : g < L.threads) (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k s) :
        Stage P L X g k s

No other hypothesis remains. A contract field about a thread's event or state is proved by
`cases stage …` with one export of each phase.

**The constructors.** Each carries

* `past`: the history record of the phase before (`Run.lean`: `StartupDone`, `ConversionDone`,
  `CarryLoadDone`, `TileDone`) at the entry index `j0` and the entry state `s0` of the phase
  the state is in. `past.state : At (code L) X g j0 s0` is the followed entry state;
  `past.out` is the exit condition of the phase before (its exit ledger: the counts at the
  entry of the classes the current phase does not count); `past.entry` goes one phase further
  back. The entry condition of the current phase is `past.conversion_in`, `past.carryLoad_in`,
  the field `hin` / `hen` of the three tile loops, `past.into` for the epilogue;
* `hj : j0 ≤ k`;
* the role fact `hr` in the three tile loops (`tid g < 128`, `warp g = 4`, `warp g = 5`);
* `hI`: the invariant of the phase at `k`, `s`.

**The last state.** The invariants of the startup, the Conversion, the CarryLoad, the Compute
and the Producer phase hold at every followed state. The Store phase and the epilogue prove
their step only for an event that is not undefined behaviour, so their invariant is guarded by
`NoUb X g k` ("none of the first `k` events of the thread is undefined behaviour"). Before an
event the guard holds (`noUb_of_lt hX hk`; `stage_event` returns it with the stage); at the
state after the thread's last event it asks that this event is not undefined behaviour. Both
also have a weak invariant unguarded (`hW`): `StoreWeak` (the state is at a position of the
Store phase with its registers, or is the phase's exit state; no ledger) and `Epilogue.InvW`
(position, registers, ordinal, number of `bar.sync 0`). After the thread's `ret` there is no
followed state, so there is no constructor for "exited".

`stage_any` is the statement for an arbitrary position (positions beyond the trace have the
state of position `(X.tr g).length`); `stage_event` is the statement at an event, with the
guard.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The phase of a followed state**: the state `s` of thread `g` before its event `k` is in
one of the seven phases of the thread's run, with the history of the run up to the phase's
entry (`past`, at the entry index `j0` and entry state `s0`) and the phase's invariant. -/
inductive Stage (P : Params) (L : Launch) (X : Execution) (g k : Nat) (s : D) : Prop where
  /-- The startup phase (instructions 0 to 386; no entry: it starts at the initial state). -/
  | startup (hI : Startup.InvE P X g k s)
  /-- The Conversion phase (387 to 621), entered at the startup's exit. -/
  | conversion {j0 : Nat} {s0 : D} (past : StartupDone P L X g j0 s0) (hj : j0 ≤ k)
      (hI : Conversion.Inv P X g j0 k s)
  /-- The CarryLoad phase (622 to 1401), entered at the Conversion's exit. -/
  | carryLoad {j0 : Nat} {s0 : D} (past : ConversionDone P L X g j0 s0) (hj : j0 ≤ k)
      (hI : CarryLoad.Inv P X g j0 k s)
  /-- The Compute phase (1402, 2106 to 2944) of a compute thread, entered at the CarryLoad's
  exit. -/
  | compute {j0 : Nat} {s0 : D} (hr : tid g < 128) (past : CarryLoadDone P L X g j0 s0)
      (hj : j0 ≤ k) (hin : Compute.In P L X g j0 s0) (hI : Compute.Inv P L X g j0 k s)
  /-- The Producer phase (1402 to 2105) of a thread of the load warp, entered at the
  CarryLoad's exit. -/
  | producer {j0 : Nat} {s0 : D} (hr : warp g = 4) (past : CarryLoadDone P L X g j0 s0)
      (hj : j0 ≤ k) (hen : Producer.Entered P L X g j0) (hI : Producer.Inv P L X g k s)
  /-- The Store phase (1402, 2945 to 3112) of a thread of the store warp, entered at the
  CarryLoad's exit. Its invariant is guarded and its weak invariant is not: see the header. -/
  | store {j0 : Nat} {s0 : D} (hr : warp g = 5) (past : CarryLoadDone P L X g j0 s0)
      (hj : j0 ≤ k) (hin : Store.In P X g j0 s0) (hI : NoUb X g k → Store.Inv P X g k s)
      (hW : StoreWeak P g s)
  /-- The epilogue (3113 to 3835), entered at the exit of the thread's tile loop. The weak
  invariant holds at every followed state, the full one is guarded: see the header. -/
  | epilogue {j0 : Nat} {s0 : D} (past : TileDone P L X g j0 s0) (hj : j0 ≤ k)
      (hW : Epilogue.InvW P X g j0 k s) (hI : NoUb X g k → Epilogue.Inv P L X g j0 k s)

/-! ### Reading the chain -/

/-- The chain has no exit: its last phase, the epilogue, has none. -/
theorem chain_no_exit {T : Phase (code L) g} {j : Nat} {s : D}
    (h : (chain P L X g T).Out 0 j s) : False := by
  obtain ⟨_, _, -, -, -, -, -, _, _, -, -, -, -, -, _, _, -, -, -, -, -, _, _, -, -, -, -, -,
    -, -, -, hF⟩ := h
  exact hF

/-- **The invariant of the chain, case by case**: the invariant of the startup; or the
startup's history record and the invariant of the Conversion; or the Conversion's record and
the invariant of the CarryLoad; or the CarryLoad's record and the invariant of the tile loop
`T`; or the tile loop's record and the invariant of the epilogue. -/
theorem chain_cases {T : Phase (code L) g} {k : Nat} {s : D}
    (h : (chain P L X g T).Inv 0 k s) :
    Startup.InvE P X g k s ∨
    (∃ j0 s0, StartupDone P L X g j0 s0 ∧ j0 ≤ k ∧ Conversion.Inv P X g j0 k s) ∨
    (∃ j0 s0, ConversionDone P L X g j0 s0 ∧ j0 ≤ k ∧ CarryLoad.Inv P X g j0 k s) ∨
    (∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧ T.Inv j0 k s) ∨
    (∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 ≤ k ∧ Epilogue.InvW P X g j0 k s ∧
      (NoUb X g k → Epilogue.Inv P L X g j0 k s)) := by
  rcases h with h | ⟨j1, s1, -, hj1, -, -, hd1, h⟩
  · exact .inl h
  rcases h with h | ⟨j2, s2, -, hj2, -, -, hd2, h⟩
  · exact .inr (.inl ⟨j1, s1, hd1, hj1, h⟩)
  rcases h with h | ⟨j3, s3, -, hj3, -, -, hd3, h⟩
  · exact .inr (.inr (.inl ⟨j2, s2, hd2, hj2, h⟩))
  rcases h with h | ⟨j4, s4, -, hj4, -, -, hd4, h⟩
  · exact .inr (.inr (.inr (.inl ⟨j3, s3, hd3, hj3, h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨j4, s4, hd4, hj4, h.1, h.2⟩)))

/-- The three roles: a thread is a compute thread, or of the load warp, or of the store
warp. -/
theorem role_cases (g : Nat) : tid g < 128 ∨ warp g = 4 ∨ warp g = 5 := by
  have := tid_lt g
  unfold tid at this
  unfold tid warp
  omega

/-! ### The case principle -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **Every followed state of a launched thread is in a phase**, the state after the thread's
last event included. -/
theorem stage {k : Nat} {s : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k s) :
    Stage P L X g k s := by
  rcases role_cases g with hr | hr | hr
  · rcases (compute_chain hpre hX hg hr).run rfl hk hσ with h | ⟨j, s1, -, -, h⟩
    · rcases chain_cases h with h | ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h⟩ |
        ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h1, h2⟩
      · exact .startup h
      · exact .conversion hd hj h
      · exact .carryLoad hd hj h
      · exact .compute hr hd hj (compute_in hpre hX hg hr hd) h
      · exact .epilogue hd hj h1 h2
    · exact (chain_no_exit h).elim
  · rcases (load_chain hpre hX hg hr).run rfl hk hσ with h | ⟨j, s1, -, -, h⟩
    · rcases chain_cases h with h | ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h⟩ |
        ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h1, h2⟩
      · exact .startup h
      · exact .conversion hd hj h
      · exact .carryLoad hd hj h
      · exact .producer hr hd hj h.1 h.2
      · exact .epilogue hd hj h1 h2
    · exact (chain_no_exit h).elim
  · rcases (store_chain hpre hX hg hr).run rfl hk hσ with h | ⟨j, s1, -, -, h⟩
    · rcases chain_cases h with h | ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h⟩ |
        ⟨j0, s0, hd, hj, h⟩ | ⟨j0, s0, hd, hj, h1, h2⟩
      · exact .startup h
      · exact .conversion hd hj h
      · exact .carryLoad hd hj h
      · exact .store hr hd hj (store_in hpre hX hg hr hd) h.2 h.1
      · exact .epilogue hd hj h1 h2
    · exact (chain_no_exit h).elim

/-- **The phase of the state before an event**, with the guard of the Store phase's and the
epilogue's invariant: no undefined-behaviour event precedes an event. -/
theorem stage_event {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) : Stage P L X g k s ∧ NoUb X g k :=
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  ⟨stage hpre hX hg (Nat.le_of_lt hk) hσ, noUb_of_lt hX hk⟩

/-- **The phase of a followed state at any position**: a position beyond the thread's trace
has the state after the thread's last event. -/
theorem stage_any {k : Nat} {s : D} (hσ : At (code L) X g k s) :
    Stage P L X g (min k (X.tr g).length) s := by
  rcases Nat.le_total k (X.tr g).length with hk | hk
  · rw [Nat.min_eq_left hk]
    exact stage hpre hX hg hk hσ
  · rw [Nat.min_eq_right hk]
    have hσ' : At (code L) X g (X.tr g).length s := by
      rw [At, ← Frame.stateAt_of_le hk]
      exact hσ
    exact stage hpre hX hg le_rfl hσ'

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

end

section

public section

/-!
# Where the states of each phase are, and how many `bar.sync 0` precede them

`Stage.lean` says which phase a followed state `s` of thread `g` is in. This file says, for
each phase, at which instructions its states are (`s.site.pc`: the index of the instruction of
the state's site) and how many `bar.sync 0` events the thread has made before the state, and
derives the inverse: the instruction of a followed state decides its phase.

**Words.** The kernel has nine `bar.sync 0` instructions (`Protocol.bar0Pcs`: 85, 110, 379,
620, 621, 1402, 3113, 3775, 3834). `bar0Of pc` of the progress layer is
`(bar0Pcs.filter (· < pc)).length`: the number of them below instruction `pc`. The count of a
thread's earlier `bar.sync 0` events is `((X.tr g).take k).countP (Execution.isBarId 0)`,
which is `Protocol.bar0Before X (g, k)` by definition (`bar0Before_eq`).

## Instruction ranges (`s.site.pc`)

| phase | lemma | from | instructions |
|---|---|---|---|
| startup | `pc_startup` | `Startup.Inv` | at most 384 |
| conversion | `pc_conversion` | `Conversion.Inv` | 387 to 621 |
| carry loads | `pc_carryLoad` | `CarryLoad.Inv` | 765 to 1401 |
| compute loop | `pc_compute` | `Compute.Inv` | 1402, or 2106 to 2944 |
| load loop | `pc_producer` | `Producer.Inv` | 1402 to 2105 (`Producer.region_producer`) |
| store loop | `pc_store` | `StoreWeak` | 1402, or 2945 to 3113 |
| epilogue | `pc_epilogue` | `Epilogue.InvW` | 3113 to 3835 |

The store loop's line is from the weak invariant, so it holds at every followed state; the
instruction 3113 in it is the phase's exit state seen through the weak invariant (only at the
state after a thread's last event, when that event is undefined behaviour; otherwise a state
at 3113 is in the epilogue).

`Stage.pc_cases` is the table as one statement. The inverses `Stage.of_pc_startup`,
`of_pc_conversion`, `of_pc_carryLoad`, `of_pc_producer`, `of_pc_compute`, `of_pc_store`,
`of_pc_epilogue` give, from the instruction of a state, the phase with its invariant and (for
the tile loops) the role. `region` is the field `region` of the progress contract
(`Proof/Schedule/Defs.lean`): which roles are at the instructions of the three tile
loops, for every followed state.

## `bar.sync 0` counts

`Stage.bar0`: at a state of any phase the thread has made `bar0Of s.site.pc` earlier
`bar.sync 0` (the field `bar0` of the progress contract; `bar0` is the same for a followed
state at any position). For the Store phase this needs the guard `NoUb X g k` (the phase's
ledger is part of its guarded invariant). Per phase:
`Startup.bar0_startup`, `bar0_conversion`, `bar0_carryLoad`, `bar0_compute`,
`Producer.bar0_producer`, `bar0_store`, `bar0_epilogue`. In numbers (`Stage.bar0_bounds`): at
most 3 in the startup; 3 or 4 in the Conversion phase (3 up to the barrier of instruction 620,
4 at the one of 621); 5 in the CarryLoad phase; 5 at the entry of a tile loop (the state at
1402) and 6 inside it; 6, 7, 8, 9 in the epilogue (6 at 3113; 7 up to 3775; 8 up to 3834; 9 at
the `ret`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Pcs)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Counting the `bar.sync 0` instructions below an instruction -/

/-- The protocol layer's count of a thread's earlier `bar.sync 0` events is the count used
here. -/
theorem bar0Before_eq (X : Execution) (g k : Nat) :
    Protocol.bar0Before X (g, k) = ((X.tr g).take k).countP (Execution.isBarId 0) := rfl

/-- **The number of `bar.sync 0` instructions below an instruction of a stretch without one**:
if no `bar.sync 0` instruction is in `[lo, hi)`, every instruction from `lo` to `hi` has as
many below it as `lo`. -/
theorem bar0_range {lo hi n pc : Nat} (hn : (bar0Pcs.filter (· < lo)).length = n)
    (hfree : ∀ x ∈ bar0Pcs, x < lo ∨ hi ≤ x) (h1 : lo ≤ pc) (h2 : pc ≤ hi) :
    (bar0Pcs.filter (· < pc)).length = n := by
  rw [← hn]
  congr 1
  refine List.filter_congr fun x hx => ?_
  rcases hfree x hx with h | h
  · rw [decide_eq_true (by omega : x < pc), decide_eq_true h]
  · rw [decide_eq_false (by omega : ¬ x < pc), decide_eq_false (by omega : ¬ x < lo)]

/-! ### The instructions of the positions of each phase -/

/-- The positions of the startup phase are at the instructions up to 384. -/
theorem startup_pos_pc (pos : Startup.Pos) : pos.site.pc ≤ 384 := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> (try fin_cases j) <;> decide

theorem conv_load_pc : ∀ j : Fin 10,
    387 < (Site.load ⟨21 + j.val, by omega⟩).pc ∧ (Site.load ⟨21 + j.val, by omega⟩).pc < 620 := by
  decide

theorem conv_store_pc : ∀ j : Fin 10,
    387 < (Site.store ⟨j.val, by omega⟩).pc ∧ (Site.store ⟨j.val, by omega⟩).pc < 620 := by
  decide

/-- **The instruction of a position of the Conversion phase**: 620 or 621 at the two
barriers, from 387 to 619 elsewhere. -/
theorem conversion_pos_pc (pos : Conversion.Pos) :
    (∃ j : Fin 2, pos = .bar j ∧ pos.site.pc = 620 + j.val) ∨
      ((Conversion.led g pos).bars = 3 ∧ 387 ≤ pos.site.pc ∧ pos.site.pc < 620) := by
  cases pos with
  | fence => exact .inr ⟨rfl, by decide, by decide⟩
  | ld j u => exact .inr ⟨rfl, Nat.le_of_lt (conv_load_pc j).1, (conv_load_pc j).2⟩
  | st j u => exact .inr ⟨rfl, Nat.le_of_lt (conv_store_pc j).1, (conv_store_pc j).2⟩
  | bar j => exact .inl ⟨j, rfl, by fin_cases j <;> rfl⟩

/-- The carry loads are at the instructions 765 to 1400. -/
theorem carry_ld_pc : ∀ j : Fin 128,
    765 ≤ (CarryLoad.ldSite j.val).pc ∧ (CarryLoad.ldSite j.val).pc ≤ 1400 := by
  decide +kernel

/-- The positions of the CarryLoad phase are at the instructions 765 to 1401. -/
theorem carryLoad_pos_pc (pos : CarryLoad.Pos) : 765 ≤ pos.site.pc ∧ pos.site.pc ≤ 1401 := by
  cases pos with
  | ld j => exact ⟨(carry_ld_pc j).1, Nat.le_succ_of_le (carry_ld_pc j).2⟩
  | fence => exact ⟨by decide, by decide⟩

/-- The instruction of the sites of a kind of the Compute phase (the bytes that the second
event of an `ldmatrix` or `stmatrix` site carries do not change its instruction). -/
@[expose]
def skPc : Compute.SK → Nat
  | .wait j => (Site.mbarWait j).pc
  | .ld j => (Site.matrixLoad j).pc
  | .ldMx j => (Site.matrixLoadMx j []).pc
  | .mma j => (Site.warpMma j).pc
  | .mv j => (Site.matrixMove j).pc
  | .st j => (Site.matrixStore j).pc
  | .stWr j => (Site.matrixStoreWr j []).pc
  | .load j => (Site.load j).pc
  | .bar j => (Site.bar j).pc
  | .fence j => (Site.fenceProxy j).pc
  | .arrive j => (Site.mbarArrive j).pc

theorem skPc_at {k : Compute.SK} {s : Site} (h : k.At s) : s.pc = skPc k := by
  cases k <;> simp only [Compute.SK.At] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨row, rfl⟩ := h; rfl)

/-- The 268 positions of a tile of the Compute phase are at the instructions 2106 to 2944. -/
theorem compute_tile_pc : ∀ n < 268,
    2106 ≤ skPc (Compute.skOf n) ∧ skPc (Compute.skOf n) ≤ 2944 := by
  decide +kernel

theorem store_ts_pc : ∀ i : Fin 16,
    2945 ≤ (Site.tensorCopy ⟨226 + i.val, by omega⟩).pc ∧
      (Site.tensorCopy ⟨226 + i.val, by omega⟩).pc ≤ 3112 := by
  decide

theorem store_gst_pc : ∀ j : Fin 8,
    2945 ≤ (Site.store ⟨10 + j.val, by omega⟩).pc ∧
      (Site.store ⟨10 + j.val, by omega⟩).pc ≤ 3112 := by
  decide

/-- **The instruction of a position of the Store phase**: 1402 at the entry, from 2945 to 3112
elsewhere. -/
theorem store_pos_pc (pos : Store.Pos) :
    (pos = .entry ∧ pos.site.pc = 1402) ∨
      (pos ≠ .entry ∧ 2945 ≤ pos.site.pc ∧ pos.site.pc ≤ 3112) := by
  have hld : 2945 ≤ (Site.load 177).pc ∧ (Site.load 177).pc ≤ 3112 := by decide
  cases pos with
  | entry => exact .inl ⟨rfl, rfl⟩
  | wait t =>
    exact .inr ⟨by simp, (by decide : 2945 ≤ (Site.mbarWait 9).pc ∧ (Site.mbarWait 9).pc ≤ 3112)⟩
  | ts t i => exact .inr ⟨by simp, store_ts_pc i⟩
  | commit t =>
    exact .inr ⟨by simp,
      (by decide : 2945 ≤ (Site.bulkCommit 0).pc ∧ (Site.bulkCommit 0).pc ≤ 3112)⟩
  | ld0 t row c => exact .inr ⟨by simp, hld⟩
  | ld1 t row c v0 => exact .inr ⟨by simp, hld⟩
  | ld2 t row c v0 v1 => exact .inr ⟨by simp, hld⟩
  | ld3 t row c v0 v1 v2 => exact .inr ⟨by simp, hld⟩
  | gst t row c j => exact .inr ⟨by simp, store_gst_pc j⟩
  | bwait t =>
    exact .inr ⟨by simp, (by decide : 2945 ≤ (Site.bulkWait 0).pc ∧ (Site.bulkWait 0).pc ≤ 3112)⟩
  | arrive t =>
    exact .inr ⟨by simp,
      (by decide : 2945 ≤ (Site.mbarArrive 6).pc ∧ (Site.mbarArrive 6).pc ≤ 3112)⟩

theorem epi_st_pc : ∀ j : Fin 128,
    3113 < (Site.store ⟨18 + j.val, by omega⟩).pc ∧
      (Site.store ⟨18 + j.val, by omega⟩).pc ≤ 3775 := by
  decide +kernel

theorem epi_ts_pc : ∀ i : Fin 16,
    3775 < (Site.tensorCopy ⟨242 + i.val, by omega⟩).pc ∧
      (Site.tensorCopy ⟨242 + i.val, by omega⟩).pc ≤ 3834 := by
  decide

/-- **The instruction of a position of the epilogue**, by the number of `bar.sync 0` before
the position: 3113 with six; up to 3775 with seven; up to 3834 with eight; 3835 with nine. -/
theorem epilogue_pos_pc (pos : Epilogue.Pos) :
    (Epilogue.bars pos = 6 ∧ pos.site.pc = 3113) ∨
    (Epilogue.bars pos = 7 ∧ 3113 < pos.site.pc ∧ pos.site.pc ≤ 3775) ∨
    (Epilogue.bars pos = 8 ∧ 3775 < pos.site.pc ∧ pos.site.pc ≤ 3834) ∨
    (Epilogue.bars pos = 9 ∧ pos.site.pc = 3835) := by
  cases pos with
  | bar7 => exact .inl ⟨rfl, rfl⟩
  | st j => exact .inr (.inl ⟨rfl, epi_st_pc j⟩)
  | fence => exact .inr (.inl ⟨rfl, by decide, by decide⟩)
  | bar8 => exact .inr (.inl ⟨rfl, by decide, by decide⟩)
  | ts i => exact .inr (.inr (.inl ⟨rfl, epi_ts_pc i⟩))
  | commit => exact .inr (.inr (.inl ⟨rfl, by decide, by decide⟩))
  | bwait => exact .inr (.inr (.inl ⟨rfl, by decide, by decide⟩))
  | bar9 => exact .inr (.inr (.inl ⟨rfl, by decide, by decide⟩))
  | exit => exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-! ### The instructions of the states of each phase -/

section
variable {k j0 : Nat} {s : D}

/-- A state of the startup phase is at an instruction up to 384. -/
theorem pc_startup (hI : Startup.Inv P X g k s) : s.site.pc ≤ 384 := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  exact startup_pos_pc pos

/-- A state of the Conversion phase is at an instruction from 387 to 621. -/
theorem pc_conversion (hI : Conversion.Inv P X g j0 k s) :
    387 ≤ s.site.pc ∧ s.site.pc ≤ 621 := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  rcases conversion_pos_pc (g := g) pos with ⟨j, -, h⟩ | ⟨-, h1, h2⟩
  · have := j.isLt
    omega
  · omega

/-- A state of the CarryLoad phase is at an instruction from 765 to 1401. -/
theorem pc_carryLoad (hI : CarryLoad.Inv P X g j0 k s) :
    765 ≤ s.site.pc ∧ s.site.pc ≤ 1401 := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  exact carryLoad_pos_pc pos

/-- **The instruction of a state of the Compute phase**, with the number of `bar.sync 0` of
the position's ledger: 1402 at the entry (five), from 2106 to 2944 inside the loop (six). -/
theorem compute_pos_pc {pos : Compute.Pos} (hr : Compute.RefAt P L g pos s) :
    ((Compute.led pos).bar0 = 5 ∧ s.site.pc = 1402) ∨
      ((Compute.led pos).bar0 = 6 ∧ 2106 ≤ s.site.pc ∧ s.site.pc ≤ 2944) := by
  cases pos with
  | entry =>
    have h : s.site = .bar 5 := hr.site
    exact .inl ⟨rfl, by rw [h]; rfl⟩
  | tile t n =>
    have h : (Compute.skOf n).At s.site := hr.site
    have hn : n < 268 := (hr.facts : Compute.Tile P L g t n s.w s.p s.x).pos
    rw [skPc_at h]
    exact .inr ⟨rfl, compute_tile_pc n hn⟩

/-- A state of the Compute phase is at instruction 1402 or at one from 2106 to 2944. -/
theorem pc_compute (hI : Compute.Inv P L X g j0 k s) :
    s.site.pc = 1402 ∨ (2106 ≤ s.site.pc ∧ s.site.pc ≤ 2944) := by
  obtain ⟨pos, hr, -⟩ := hI
  rcases compute_pos_pc hr with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr h

/-- A state of the Producer phase is at an instruction from 1402 to 2105. -/
theorem pc_producer (hI : Producer.Inv P L X g k s) : 1402 ≤ s.site.pc ∧ s.site.pc ≤ 2105 :=
  Producer.region_producer hI

/-- A state with the weak invariant of the Store phase is at instruction 1402 (the entry), at
one from 2945 to 3112, or at 3113 (the exit state). -/
theorem pc_store (hW : StoreWeak P g s) :
    s.site.pc = 1402 ∨ (2945 ≤ s.site.pc ∧ s.site.pc ≤ 3113) := by
  rcases hW with ⟨pos, hr⟩ | hx
  · rw [hr.site]
    rcases store_pos_pc pos with ⟨-, h⟩ | ⟨-, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, Nat.le_succ_of_le h2⟩
  · rw [hx.site]
    exact .inr ⟨by decide, by decide⟩

/-- A state of the Store phase's invariant is at instruction 1402 or at one from 2945 to
3112. -/
theorem pc_store_inv (hI : Store.Inv P X g k s) :
    s.site.pc = 1402 ∨ (2945 ≤ s.site.pc ∧ s.site.pc ≤ 3112) := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  rcases store_pos_pc pos with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr h

/-- A state of the epilogue is at an instruction from 3113 to 3835. -/
theorem pc_epilogue (hW : Epilogue.InvW P X g j0 k s) :
    3113 ≤ s.site.pc ∧ s.site.pc ≤ 3835 := by
  obtain ⟨pos, hr, -⟩ := hW
  rw [hr.site]
  rcases epilogue_pos_pc pos with ⟨-, h⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h⟩ <;> omega

/-! ### The `bar.sync 0` counts of the states of each phase -/

/-- **A state of the Conversion phase has `bar0Of pc` earlier `bar.sync 0`**: three up to the
barrier of instruction 620, four at the one of 621. -/
theorem bar0_conversion (hI : Conversion.Inv P X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = (Conversion.led g pos).bars :=
    congrArg Startup.Led.bars hl
  rw [h1, hr.site]
  rcases conversion_pos_pc (g := g) pos with ⟨j, rfl, h⟩ | ⟨hb, h2, h3⟩
  · rw [h]
    fin_cases j <;> rfl
  · rw [hb]
    exact (bar0_range (lo := 387) (hi := 620) (by decide) (by decide) h2 (Nat.le_of_lt h3)).symm

/-- **A state of the CarryLoad phase has five earlier `bar.sync 0`**, which is `bar0Of pc`. -/
theorem bar0_carryLoad (hI : CarryLoad.Inv P X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = 5 ∧
      (bar0Pcs.filter (· < s.site.pc)).length = 5 := by
  have hpc := pc_carryLoad hI
  obtain ⟨pos, hr, hl, -⟩ := hI
  exact ⟨congrArg Startup.Led.bars hl,
    bar0_range (lo := 622) (hi := 1402) (by decide) (by decide) (by omega) (by omega)⟩

/-- **A state of the Compute phase has `bar0Of pc` earlier `bar.sync 0`**: five at the entry
(instruction 1402), six inside the loop. -/
theorem bar0_compute (hI : Compute.Inv P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = (Compute.led pos).bar0 :=
    congrArg Compute.Led.bar0 hl
  rw [h1]
  rcases compute_pos_pc hr with ⟨hb, h⟩ | ⟨hb, h2, h3⟩
  · rw [hb, h]
    rfl
  · rw [hb]
    exact (bar0_range (lo := 1403) (hi := 3113) (by decide) (by decide) (by omega)
      (by omega)).symm

/-- The ledger of a position of the Store phase other than the entry has six `bar.sync 0`
(the entry has five). -/
theorem store_led_bars {len : Nat} {pos : Store.Pos} (hp : pos ≠ .entry) :
    (Store.led len pos).bars = 6 := by
  cases pos <;> first
    | exact absurd rfl hp
    | rfl
    | (simp only [Store.led]; split <;> rfl)

/-- **A state of the Store phase's invariant has `bar0Of pc` earlier `bar.sync 0`**: five at
the entry (instruction 1402), six inside the loop. -/
theorem bar0_store (hI : Store.Inv P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl⟩ := hI
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) =
      (Store.led (P.length (seqOf P g)) pos).bars := congrArg Store.Led.bars hl
  rw [h1, hr.site]
  rcases store_pos_pc pos with ⟨rfl, h⟩ | ⟨hne, h2, h3⟩
  · rw [h]
    rfl
  · rw [store_led_bars hne]
    exact (bar0_range (lo := 1403) (hi := 3113) (by decide) (by decide) (by omega)
      (by omega)).symm

/-- **A state of the epilogue has `bar0Of pc` earlier `bar.sync 0`**: six at instruction
3113, seven up to 3775, eight up to 3834, nine at the `ret`. From the weak invariant, so at
every followed state of the epilogue. -/
theorem bar0_epilogue (hW : Epilogue.InvW P X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, -, -, hb⟩ := hW
  rw [hb, hr.site]
  rcases epilogue_pos_pc pos with ⟨hb, h⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h⟩
  · rw [hb, h]
    rfl
  · rw [hb]
    exact (bar0_range (lo := 3114) (hi := 3775) (by decide) (by decide) (by omega) h2).symm
  · rw [hb]
    exact (bar0_range (lo := 3776) (hi := 3834) (by decide) (by decide) (by omega) h2).symm
  · rw [hb, h]
    rfl

/-! ### By stage -/

/-- **The instructions of the states of each stage**, with the roles of the three tile
loops. -/
theorem Stage.pc_cases (h : Stage P L X g k s) :
    s.site.pc ≤ 384 ∨ (387 ≤ s.site.pc ∧ s.site.pc ≤ 621) ∨
    (765 ≤ s.site.pc ∧ s.site.pc ≤ 1401) ∨
    (tid g < 128 ∧ (s.site.pc = 1402 ∨ (2106 ≤ s.site.pc ∧ s.site.pc ≤ 2944))) ∨
    (warp g = 4 ∧ 1402 ≤ s.site.pc ∧ s.site.pc ≤ 2105) ∨
    (warp g = 5 ∧ (s.site.pc = 1402 ∨ (2945 ≤ s.site.pc ∧ s.site.pc ≤ 3113))) ∨
    (3113 ≤ s.site.pc ∧ s.site.pc ≤ 3835) := by
  cases h with
  | startup hI => exact .inl (pc_startup hI.inv)
  | conversion _ _ hI => exact .inr (.inl (pc_conversion hI))
  | carryLoad _ _ hI => exact .inr (.inr (.inl (pc_carryLoad hI)))
  | compute hr _ _ _ hI => exact .inr (.inr (.inr (.inl ⟨hr, pc_compute hI⟩)))
  | producer hr _ _ _ hI => exact .inr (.inr (.inr (.inr (.inl ⟨hr, pc_producer hI⟩))))
  | store hr _ _ _ _ hW => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hr, pc_store hW⟩)))))
  | epilogue _ _ hW _ => exact .inr (.inr (.inr (.inr (.inr (.inr (pc_epilogue hW))))))

/-- **Every followed state of a stage has `bar0Of pc` earlier `bar.sync 0` events** (the field
`bar0` of the progress contract), given, for the Store phase, that no undefined-behaviour
event precedes the position. -/
theorem Stage.bar0 (h : Stage P L X g k s) (hub : NoUb X g k) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  cases h with
  | startup hI => exact Startup.bar0_startup hI.inv
  | conversion _ _ hI => exact bar0_conversion hI
  | carryLoad _ _ hI =>
    obtain ⟨h1, h2⟩ := bar0_carryLoad hI
    rw [h1, h2]
  | compute _ _ _ _ hI => exact bar0_compute hI
  | producer _ _ _ _ hI => exact Producer.bar0_producer hI
  | store _ _ _ _ hI _ => exact bar0_store (hI hub)
  | epilogue _ _ hW _ => exact bar0_epilogue hW

/-- **The `bar.sync 0` counts of the stages, in numbers** (`n` is the thread's count of
earlier `bar.sync 0` events): at most 3 in the startup; 3 or 4 in the Conversion phase; 5 in
the CarryLoad phase; 5 or 6 in a tile loop (5 exactly at instruction 1402); from 6 to 9 in the
epilogue. -/
theorem Stage.bar0_bounds (h : Stage P L X g k s) (hub : NoUb X g k) :
    let n := ((X.tr g).take k).countP (Execution.isBarId 0)
    (s.site.pc ≤ 384 → n ≤ 3) ∧ (387 ≤ s.site.pc → s.site.pc ≤ 620 → n = 3) ∧
    (s.site.pc = 621 → n = 4) ∧ (621 < s.site.pc → s.site.pc ≤ 1402 → n = 5) ∧
    (1402 < s.site.pc → s.site.pc ≤ 3113 → n = 6) ∧ (3113 < s.site.pc → 7 ≤ n ∧ n ≤ 9) := by
  intro n
  have hn : n = (bar0Pcs.filter (· < s.site.pc)).length := h.bar0 hub
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 => ?_⟩
  · rw [hn]
    have h3 : (bar0Pcs.filter (· < s.site.pc)).length ≤ (bar0Pcs.filter (· < 385)).length :=
      (List.monotone_filter_right _ fun a ha => by
        simp only [decide_eq_true_eq] at ha ⊢
        omega).length_le
    exact h3
  · rw [hn]
    exact bar0_range (lo := 387) (hi := 620) (by decide) (by decide) h1 h2
  · rw [hn, h1]
    rfl
  · rw [hn]
    exact bar0_range (lo := 622) (hi := 1402) (by decide) (by decide) (by omega) h2
  · rw [hn]
    exact bar0_range (lo := 1403) (hi := 3113) (by decide) (by decide) (by omega) h2
  · rw [hn]
    constructor
    · have h3 : (bar0Pcs.filter (· < 3114)).length ≤ (bar0Pcs.filter (· < s.site.pc)).length :=
        (List.monotone_filter_right _ fun a ha => by
          simp only [decide_eq_true_eq] at ha ⊢
          omega).length_le
      exact h3
    · exact List.length_filter_le _ _

/-! ### From the instruction to the stage -/

/-- A followed state at an instruction below 387 is in the startup phase. -/
theorem Stage.of_pc_startup (h : Stage P L X g k s) (hpc : s.site.pc < 387) :
    Startup.InvE P X g k s := by
  cases h with
  | startup hI => exact hI
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store _ _ _ _ _ hW => have := pc_store hW; omega
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction from 387 to 621 is in the Conversion phase. -/
theorem Stage.of_pc_conversion (h : Stage P L X g k s) (h1 : 387 ≤ s.site.pc)
    (h2 : s.site.pc ≤ 621) :
    ∃ j0 s0, StartupDone P L X g j0 s0 ∧ j0 ≤ k ∧ Conversion.Inv P X g j0 k s := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion past hj hI => exact ⟨_, _, past, hj, hI⟩
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store _ _ _ _ _ hW => have := pc_store hW; omega
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction from 622 to 1401 is in the CarryLoad phase. -/
theorem Stage.of_pc_carryLoad (h : Stage P L X g k s) (h1 : 621 < s.site.pc)
    (h2 : s.site.pc < 1402) :
    ∃ j0 s0, ConversionDone P L X g j0 s0 ∧ j0 ≤ k ∧ CarryLoad.Inv P X g j0 k s := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad past hj hI => exact ⟨_, _, past, hj, hI⟩
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store _ _ _ _ _ hW => have := pc_store hW; omega
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction of the load leader's loop (1403 to 2105) is a state of
the Producer phase of a thread of the load warp. -/
theorem Stage.of_pc_producer (h : Stage P L X g k s) (h1 : 1402 < s.site.pc)
    (h2 : s.site.pc ≤ 2105) :
    warp g = 4 ∧ ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧
      Producer.Entered P L X g j0 ∧ Producer.Inv P L X g k s := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer hr past hj hen hI => exact ⟨hr, _, _, past, hj, hen, hI⟩
  | store _ _ _ _ _ hW => have := pc_store hW; omega
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction of the compute loop (2106 to 2944) is a state of the
Compute phase of a compute thread. -/
theorem Stage.of_pc_compute (h : Stage P L X g k s) (h1 : 2105 < s.site.pc)
    (h2 : s.site.pc ≤ 2944) :
    tid g < 128 ∧ ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧
      Compute.In P L X g j0 s0 ∧ Compute.Inv P L X g j0 k s := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute hr past hj hin hI => exact ⟨hr, _, _, past, hj, hin, hI⟩
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store _ _ _ _ _ hW => have := pc_store hW; omega
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction of the store leader's loop (2945 to 3112) is a state of
the Store phase of a thread of the store warp (its invariant is guarded: `Stage.lean`). -/
theorem Stage.of_pc_store (h : Stage P L X g k s) (h1 : 2944 < s.site.pc)
    (h2 : s.site.pc ≤ 3112) :
    warp g = 5 ∧ ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧ Store.In P X g j0 s0 ∧
      (NoUb X g k → Store.Inv P X g k s) ∧ StoreWeak P g s := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store hr past hj hin hI hW => exact ⟨hr, _, _, past, hj, hin, hI, hW⟩
  | epilogue _ _ hW _ => have := pc_epilogue hW; omega

/-- A followed state at an instruction after 3113, or at 3113 when no undefined-behaviour
event precedes the position, is a state of the epilogue. -/
theorem Stage.of_pc_epilogue (h : Stage P L X g k s) (h1 : 3113 ≤ s.site.pc)
    (hub : NoUb X g k ∨ 3113 < s.site.pc) :
    ∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 ≤ k ∧ Epilogue.InvW P X g j0 k s ∧
      (NoUb X g k → Epilogue.Inv P L X g j0 k s) := by
  cases h with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer _ _ _ _ hI => have := pc_producer hI; omega
  | store _ _ _ _ hI hW =>
    rcases hub with hub | hgt
    · have := pc_store_inv (hI hub)
      omega
    · have := pc_store hW
      omega
  | epilogue past hj hW hI => exact ⟨_, _, past, hj, hW, hI⟩

end

/-! ### The fields `bar0` and `region` of the progress contract -/

/-- **The field `bar0` of the progress contract**, at every position: the followed state of a
launched thread has `bar0Of s.site.pc` earlier `bar.sync 0` events, given that no
undefined-behaviour event precedes the position (needed in the Store phase only). -/
theorem bar0 (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k : Nat} {s : D} (hσ : At (code L) X g k s) (hub : NoUb X g k) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  rcases Nat.le_total k (X.tr g).length with hk | hk
  · exact (stage hpre hX hg hk hσ).bar0 hub
  · have hσ' : At (code L) X g (X.tr g).length s := by
      rw [At, ← Frame.stateAt_of_le hk]
      exact hσ
    rw [List.take_of_length_le hk, ← List.take_length (l := X.tr g)]
    exact (stage hpre hX hg le_rfl hσ').bar0 (hub.mono hk)


/-- **Who is inside which tile loop**: a launched thread whose followed state is at an
instruction of the load leader's loop (1403 to 2105) is of the load warp, at one of the
compute loop (2106 to 2944) it is a compute thread, at one of the store leader's loop (2945 to
3112) it is of the store warp. For every position `k`. (`block_mod hpre : g % L.block = tid g`
turns the roles into the contract's form.) -/
theorem region (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k : Nat} {s : D} (hσ : At (code L) X g k s) :
    (1402 < s.site.pc → s.site.pc ≤ 2105 → 128 ≤ tid g ∧ tid g < 160) ∧
    (2105 < s.site.pc → s.site.pc ≤ 2944 → tid g < 128) ∧
    (2944 < s.site.pc → s.site.pc ≤ 3112 → 160 ≤ tid g) := by
  have hst := stage_any hpre hX hg hσ
  have hc := hst.pc_cases
  have h4 := warp_eq4_iff g
  have h5 := warp_eq5_iff g
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rcases hc with h | h | h | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | h
    · omega
    · omega
    · omega
    · omega
    · exact h4.mp hr
    · omega
    · omega
  · rcases hc with h | h | h | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | h
    · omega
    · omega
    · omega
    · exact hr
    · omega
    · omega
    · omega
  · rcases hc with h | h | h | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact h5.mp hr
    · omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# Tracking: the machine follows every thread; where a thread's machine can stop

**Words.** The machine of thread `g` *follows* the thread up to position `k` when
`Frame.stateAt (code L) X g k = some (some s)` (`At (code L) X g k s`: a *followed state*). It
has *given up* when the value is `some none` (the machine declines to describe the thread
further) and the thread is *dead* when the value is `none` (the machine's successor along an
event was `none`: the event leads to a faulted state whose next event is undefined behaviour,
or the event was the thread's `ret`).

* `later : Startup.Later P L X` — what the startup phase asked of the later phases
  (`Ref/Startup/Shfl.lean`): a followed state of a thread that has left the startup phase is at
  no site of the startup phase. From `stage_any` and the instruction ranges of `Sites.lean`:
  a state at a startup site is at an instruction up to 384, so it is in the startup stage,
  and a thread in the startup stage has not left it (`Startup.Inv.not_left`).
* `tracked : Frame.Tracked (code L) X` — **no machine gives up**, for every consistent
  execution under the precondition (`Startup.tracked` with `later`). `shflWarp` is the
  startup's complete statement about shuffles, for the record.
* `followed_event`: an event that is not undefined behaviour fires from a followed state
  (`Frame.event_state` with `tracked`); `event_stage`: that state is in a stage, and the
  guard `NoUb` holds at it. This is the entry point for a contract field about an event.
* `dead_cases`: **where a thread can die.** If the machine's successor along an event of a
  launched thread, from a followed state, is `none` and the event is not the thread's `ret`,
  then the state is in the Conversion, the CarryLoad, the Compute or the Store phase. In the
  startup phase, the Producer phase and the epilogue every successor is a state
  (`Startup.inv_next`, `Producer.producer_followed`, `Epilogue.step_at`). In the four phases
  named, a dead successor is excluded by a *data condition* that the value layer proves (the
  bytes a load returned rebuild to a value, a value converts; `Conversion.conversion_ok`,
  `CarryLoad.carry_ok`, the Compute phase's and `Store.next_at`'s conditions).
* `Alive L X`: no event of a launched thread other than its `ret` leads from a followed state
  to a dead one. `followed`: **under `Alive`, every position of a launched thread up to the
  end of its trace has a followed state**, unless the thread has exited before it. This is
  the form of "no event leads to a dead or given-up state" that can be proved in the reference
  layer: without `Alive` it is false for an execution in which a load returns bytes that do
  not rebuild (the value layer excludes such executions, the reference layer cannot).
  `alive_of`: `Alive` from the four phases' share, in the shape of `dead_cases`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- A thread that has left the startup phase at or before a position has left it at or before
the end of its trace: positions beyond the trace have the state and the ledger of the last
one. -/
theorem left_min {k : Nat} (h : Startup.Left P L X g k) :
    Startup.Left P L X g (min k (X.tr g).length) := by
  obtain ⟨j, hj, s0, hσ0, ho⟩ := h
  rcases Nat.le_total j (X.tr g).length with hjl | hjl
  · exact ⟨j, Nat.le_min.mpr ⟨hj, hjl⟩, s0, hσ0, ho⟩
  · refine ⟨(X.tr g).length, Nat.le_min.mpr ⟨by omega, le_rfl⟩, s0, ?_, ho.1, ?_⟩
    · rw [← Frame.stateAt_of_le hjl]
      exact hσ0
    · have h2 := ho.2
      rwa [List.take_of_length_le hjl, ← List.take_length (l := X.tr g)] at h2

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **A followed state of a thread that has left the startup phase is at no site of the
startup phase**: what the startup phase asked of the later phases. -/
theorem later : Startup.Later P L X := by
  intro g k s hg hleft hσ pos hsite
  have hst := stage_any hpre hX hg hσ
  have hpc : s.site.pc ≤ 384 := by
    rw [hsite]
    exact startup_pos_pc pos
  exact (hst.of_pc_startup (by omega)).inv.not_left (left_min hleft)

/-- **Every launched thread is followed by its machine**: no machine gives up, in any
consistent execution under the precondition. -/
theorem tracked : Frame.Tracked (code L) X :=
  Startup.tracked hpre hX (later hpre hX)

/-- Every shuffle of a launched thread returned a value whose word is the thread's warp
index. -/
private theorem shflWarp : ∀ g < L.threads, Startup.ShflWarp X g :=
  Startup.shflWarp hpre hX (later hpre hX)

/-- **An event that is not undefined behaviour fires from a followed state.** -/
theorem followed_event {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) : ∃ s, At (code L) X g k s :=
  Frame.event_state (sounds hpre) hX (tracked hpre hX) he hub

/-- **An event that is not undefined behaviour fires from a followed state, which is in a
stage**, and no undefined-behaviour event precedes it (so the guards of the Store phase's and
the epilogue's invariant hold). The event's thread is launched (`Frame.lt_of_get hX he`). -/
theorem event_stage {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hne : ∀ f, e.kind ≠ .ub f) :
    ∃ s, At (code L) X g k s ∧ Stage P L X g k s ∧ NoUb X g k := by
  obtain ⟨s, hσ⟩ := followed_event hpre hX he fun pc f h => hne f (by rw [h])
  obtain ⟨hst, hub⟩ := stage_event hpre hX (Frame.lt_of_get hX he) he hσ
  exact ⟨s, hσ, hst, hub⟩

/-- **Where a thread can die**: if the machine's successor along an event of a launched
thread, from a followed state, is dead, and the event is not the thread's `ret`, then the
state is in the Conversion, the CarryLoad, the Compute or the Store phase (where a data
condition of the value layer excludes it). -/
theorem dead_cases (hg : g < L.threads) {k : Nat} {s : D} {e : Event}
    (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hn : Thread.next L g s e = none) (hx : ∀ pc, e ≠ ⟨pc, .exit⟩) :
    (∃ j0, Conversion.Inv P X g j0 k s) ∨ (∃ j0, CarryLoad.Inv P X g j0 k s) ∨
      (tid g < 128 ∧ ∃ j0, Compute.Inv P L X g j0 k s) ∨
      (warp g = 5 ∧ Store.Inv P X g k s) := by
  obtain ⟨hst, hub⟩ := stage_event hpre hX hg he hσ
  cases hst with
  | startup hI =>
    obtain ⟨s', hσ', -⟩ := Startup.inv_next hpre hX hg he hσ hI
    rw [Frame.stateAt_succ he, hσ] at hσ'
    have hn' : Thread.next L g s e = some (some s') := hσ'
    rw [hn] at hn'
    cases hn'
  | conversion _ _ hI => exact .inl ⟨_, hI⟩
  | carryLoad _ _ hI => exact .inr (.inl ⟨_, hI⟩)
  | compute hr _ _ _ hI => exact .inr (.inr (.inl ⟨hr, _, hI⟩))
  | producer hr _ _ _ hI =>
    obtain ⟨s', hn'⟩ := Producer.producer_followed hpre hX hg hr he hσ hI
    rw [hn] at hn'
    cases hn'
  | store hr _ _ _ hI _ => exact .inr (.inr (.inr ⟨hr, hI hub⟩))
  | epilogue _ _ _ hI =>
    exfalso
    obtain ⟨pos, hr, -⟩ := hI hub
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = pos.site := hr.site
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    obtain ⟨hev, hnx⟩ := Epilogue.step_at hpre hg pos hr hat hc hf
    by_cases hne : pos = .exit
    · subst hne
      have hev' : e = ⟨3835, .exit⟩ := hev
      exact hx 3835 hev'
    · obtain ⟨d', hd, -⟩ := hnx hne
      rw [hn] at hd
      cases hd

end

/-- **No thread dies**: no event of a launched thread other than its `ret` leads from a
followed state to a dead state. The reference layer proves this for the startup phase, the
Producer phase and the epilogue (`dead_cases`); for the other four phases it is the value
layer's data conditions. -/
@[expose]
def Alive (L : Launch) (X : Execution) : Prop :=
  ∀ g k s e, g < L.threads → X.get (g, k) = some e → At (code L) X g k s →
    (∀ pc, e ≠ ⟨pc, .exit⟩) → Thread.next L g s e ≠ none

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **`Alive` from the four phases with a data condition**: it is enough that the successor
along an event is not dead at the states of the Conversion, the CarryLoad, the Compute and the
Store phase. -/
theorem alive_of
    (h : ∀ g k s e, g < L.threads → X.get (g, k) = some e → At (code L) X g k s →
      ((∃ j0, Conversion.Inv P X g j0 k s) ∨ (∃ j0, CarryLoad.Inv P X g j0 k s) ∨
        (tid g < 128 ∧ ∃ j0, Compute.Inv P L X g j0 k s) ∨
        (warp g = 5 ∧ Store.Inv P X g k s)) → Thread.next L g s e ≠ none) :
    Alive L X :=
  fun g k s e hg he hσ hx hn => h g k s e hg he hσ (dead_cases hpre hX hg he hσ hn hx) hn

/-- **Every position of a launched thread has a followed state**, up to the end of its
trace, when no thread dies (`Alive`) and the thread has not exited before the position. -/
theorem followed (ha : Alive L X) (hg : g < L.threads) {k : Nat}
    (hk : k ≤ (X.tr g).length) (hx : ∀ i pc, i < k → X.get (g, i) ≠ some ⟨pc, .exit⟩) :
    ∃ s, At (code L) X g k s := by
  induction k with
  | zero => exact ⟨_, at_zero⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih (by omega) fun i pc hi => hx i pc (by omega)
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hne : ∀ pc, e ≠ ⟨pc, .exit⟩ := fun pc h => hx k pc (Nat.lt_succ_self k) (h ▸ he)
    have hsucc : Frame.stateAt (code L) X g (k + 1) = Thread.next L g s e := by
      rw [Frame.stateAt_succ he, hs]
      rfl
    cases hnext : Thread.next L g s e with
    | none => exact absurd hnext (ha g k s e hg he hs hne)
    | some σ =>
      cases σ with
      | none =>
        rw [hnext] at hsucc
        exact absurd hsucc (tracked hpre hX g (k + 1) hg)
      | some s' =>
        rw [hnext] at hsucc
        exact ⟨s', hsucc⟩

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

public section

/-!
# A worked example of the case principle

How a fact about an event of a thread is proved from the chain. The statement: **a matrix
event is made by a compute thread, at a state of the Compute phase** (with the phase's entry
and invariant, which is what the Compute phase's exports for the matrix fields of the contracts
take). The proof has the three steps of every such proof:

1. `event_stage` (`Tracked.lean`): an event that is not undefined behaviour fires from a
   followed state, and that state is in a stage;
2. `Ref/Kinds.lean`: an event of a kind is fired only at a site of that kind (here
   `not_class_of_kind` with `firedOnly_isMatrix`);
3. `Sites.lean`: the instruction of the site decides the stage and the role (here
   `Stage.of_pc_compute`), which hands over the phase's invariant.

A proof by cases looks the same with `cases hst with | startup hI => … | …` in step 3 and
one export of each phase; `Sites.lean: Stage.bar0` is such a proof (the field `bar0` of the
progress contract, from one `bar0` lemma per phase).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Example
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g k : Nat}

/-- The sites that fire a matrix event are instructions of the compute loop (2106 to
2944). -/
theorem matrix_site_pc (s : Site) (h : s.kind ∈ matrixKinds) : 2105 < s.pc ∧ s.pc ≤ 2944 := by
  have h1 : ∀ j : Fin 104, 2105 < (Site.warpMma j).pc ∧ (Site.warpMma j).pc ≤ 2944 := by
    decide +kernel
  have h2 : ∀ j : Fin 16, 2105 < (Site.matrixMove j).pc ∧ (Site.matrixMove j).pc ≤ 2944 := by
    decide +kernel
  have h3 : ∀ j : Fin 18, 2105 < (Site.matrixStore j).pc ∧ (Site.matrixStore j).pc ≤ 2944 := by
    decide +kernel
  have h4 : ∀ j : Fin 44, 2105 < (Site.matrixLoad j).pc ∧ (Site.matrixLoad j).pc ≤ 2944 := by
    decide +kernel
  cases s with
  | warpMma j => exact h1 j
  | matrixMove j => exact h2 j
  | matrixStore j => exact h3 j
  | matrixLoadMx j row => exact h4 j
  | _ => simp [Site.kind, matrixKinds] at h

/-- **A matrix event is made by a compute thread at a state of the Compute phase.** -/
theorem matrix_in_compute (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) {e : Event}
    (he : X.get (g, k) = some e) (hm : isMatrix e = true) :
    tid g < 128 ∧ ∃ s j0 s0, At (code L) X g k s ∧ CarryLoadDone P L X g j0 s0 ∧
      Compute.In P L X g j0 s0 ∧ Compute.Inv P L X g j0 k s := by
  -- 1. the event is not undefined behaviour, so it fires from a followed state in a stage
  have hne : ∀ f, e.kind ≠ .ub f := by
    intro f hf
    obtain ⟨pc, kd⟩ := e
    subst hf
    cases hm
  obtain ⟨s, hσ, hst, -⟩ := event_stage hpre hX he hne
  -- 2. `Ref/Kinds`: a matrix event is fired at a matrix site
  have hkind : s.site.kind ∈ matrixKinds := by
    by_contra hκ
    rw [not_class_of_kind (sounds hpre) hX firedOnly_isMatrix he hσ hκ] at hm
    cases hm
  -- 3. `Sites.lean`: the instruction of the site decides the stage and the role
  obtain ⟨h1, h2⟩ := matrix_site_pc s.site hkind
  obtain ⟨hr, j0, s0, past, -, hin, hI⟩ := hst.of_pc_compute h1 h2
  exact ⟨hr, s, j0, s0, hσ, past, hin, hI⟩

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Example

end

end

section

public section

/-!
# The numbers of the progress contract, for the whole run of a thread

The progress contract (`Proof/Schedule/Defs.lean: RefProgress L mem0 X I`) is stated for
numbers `I : Nums` that the reference layer chooses (`Proof/Schedule/Defs.lean`): the tile
count of a thread's block, the tile index of a state of the thread's machine and the number of
counted events the thread can still make from a state (a *counted* event is every event but a
failed poll of an mbarrier). This file defines them, `nums P L`, as functions of the state alone,
pieced together from the numbers of the seven phases of a thread's run by the instruction the
state is at (`d.site.pc`) and the thread's role (`tid g`, the thread's index in its block: a
compute thread has `tid g < 128`, the load warp is 128 to 159, the store warp 160 to 191).

**The tile count** is `Protocol.ctaTiles P (g / L.block)`: the tiles of the sequence of the
thread's block.

**The tile index** (`Progress.tileNum`): 0 up to the `bar.sync 0` of instruction 1402 (the
convention of the contract's field `tile_start`); the tile count from the `bar.sync 0` of
instruction 3113 on (`tile_end`); in between the tile index of the thread's tile loop:
`Compute.tileOf`, `Producer.tileOf` or `Store.tileOf`, by role.

**The counted events left** (`Progress.leftNum`): each phase has a number of events left in the
phase, read off the state; the number for the whole run adds a base per phase, chosen from the
last phase backwards so that the step from a phase into the next one does not raise the sum:

| instructions | phase | events left |
|---|---|---|
| up to 386 | startup | `2305 + 3100 T + Startup.leftOf` |
| 387 to 621 | conversion | `2130 + 3100 T + Conversion.leftOf` |
| 622 to 1401 | carry loads | `727 + 3100 T + CarryLoad.leftOf` |
| 1402 to 3112 | tile loop, by role | `723 +` `Compute.leftOf`, `Producer.leftOf`, `Store.leftOf` |
| from 3113 | epilogue | `3836 -` the instruction |

`T` is the tile count of the thread's sequence. The epilogue is a straight line of code for
every role, so the distance of the instruction from the end of the program bounds its events.
The bases are not tight: 3100 per tile is more than any role needs.

**The bound** `bound P`: at most `2705 + 100 N + 3100 * tiles (the number of tokens)` counted
events are left at the first state of every thread (`N` sequences).

Everything but `nums` and `bound` is in the sub-namespace `Assembly.Progress`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (ctaTiles)

noncomputable section

namespace Progress

/-- **The tile index of a state**: 0 up to instruction 1402, the tile count of the thread's
block from instruction 3113 on, and in between the tile index of the thread's tile loop. -/
@[expose]
def tileNum (P : Params) (L : Launch) (g : Nat) (d : D) : Nat :=
  if d.site.pc ≤ 1402 then 0
  else if 3113 ≤ d.site.pc then ctaTiles P (g / L.block)
  else if tid g < 128 then Compute.tileOf P g d
  else if tid g < 160 then Producer.tileOf P g d
  else Store.tileOf d

/-- The counted events left in the tile loop of the thread's role, read off a state. -/
@[expose]
def loopLeft (P : Params) (g : Nat) (d : D) : Nat :=
  if tid g < 128 then Compute.leftOf P g d
  else if tid g < 160 then Producer.leftOf P g d
  else Store.leftOf P g d

/-- **The counted events a thread can still make from a state, at most**: the events left in
the phase the state's instruction belongs to, plus a bound on the events of the later phases
(see the table in the header). -/
@[expose]
def leftNum (P : Params) (g : Nat) (d : D) : Nat :=
  if d.site.pc < 387 then 2305 + 3100 * tiles (P.length (seqOf P g)) + Startup.leftOf P g d
  else if d.site.pc < 622 then
    2130 + 3100 * tiles (P.length (seqOf P g)) + Conversion.leftOf g d
  else if d.site.pc < 1402 then 727 + 3100 * tiles (P.length (seqOf P g)) + CarryLoad.leftOf d
  else if d.site.pc < 3113 then 723 + loopLeft P g d
  else 3836 - d.site.pc

end Progress

/-- **The numbers of the progress contract**: the tile count of a thread's block, the tile
index of a state and the counted events left at a state. -/
@[expose]
def nums (P : Params) (L : Launch) : Proof.Progress.Nums where
  tiles g := ctaTiles P (g / L.block)
  tile := Progress.tileNum P L
  left := Progress.leftNum P

/-- **The bound on the counted events of a thread**: `2705 + 100 N` for the startup, the
conversion and the carry loads of a launch with `N` sequences, and 3100 per tile of a sequence
as long as the whole batch. -/
@[expose]
def bound (P : Params) : Nat := 2705 + 100 * P.sequences + 3100 * tiles P.total

namespace Progress

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The tile count of the contract is the tile count of the thread's sequence. -/
theorem tiles_eq (hpre : Pre P L mem0) (g : Nat) :
    ctaTiles P (g / L.block) = tiles (P.length (seqOf P g)) := by
  simp only [ctaTiles, seqOf, hpre.block]

/-- The role of a thread in the contract's terms. -/
theorem role_eq (hpre : Pre P L mem0) (g : Nat) : g % L.block = tid g := block_mod hpre

/-- The warp of a thread in the contract's terms. -/
theorem warp_eq (hpre : Pre P L mem0) (g : Nat) : g % L.block / 32 = warp g := by
  rw [block_mod hpre]
  rfl

/-! ### The tile index, by instruction -/

theorem tileNum_start {d : D} (h : d.site.pc ≤ 1402) : tileNum P L g d = 0 := by
  simp only [tileNum, h, ↓reduceIte]

theorem tileNum_end {d : D} (h : 3113 ≤ d.site.pc) :
    tileNum P L g d = ctaTiles P (g / L.block) := by
  have h1 : ¬ d.site.pc ≤ 1402 := by omega
  simp only [tileNum, h1, h, ↓reduceIte]

theorem tileNum_compute {d : D} (h1 : 1402 < d.site.pc) (h2 : d.site.pc < 3113)
    (hr : tid g < 128) : tileNum P L g d = Compute.tileOf P g d := by
  have h3 : ¬ d.site.pc ≤ 1402 := by omega
  have h4 : ¬ 3113 ≤ d.site.pc := by omega
  simp only [tileNum, h3, h4, hr, ↓reduceIte]

theorem tileNum_producer {d : D} (h1 : 1402 < d.site.pc) (h2 : d.site.pc < 3113)
    (hr : warp g = 4) : tileNum P L g d = Producer.tileOf P g d := by
  have h3 : ¬ d.site.pc ≤ 1402 := by omega
  have h4 : ¬ 3113 ≤ d.site.pc := by omega
  obtain ⟨h5, h6⟩ := (warp_eq4_iff g).mp hr
  have h7 : ¬ tid g < 128 := by omega
  simp only [tileNum, h3, h4, h6, h7, ↓reduceIte]

theorem tileNum_store {d : D} (h1 : 1402 < d.site.pc) (h2 : d.site.pc < 3113)
    (hr : warp g = 5) : tileNum P L g d = Store.tileOf d := by
  have h3 : ¬ d.site.pc ≤ 1402 := by omega
  have h4 : ¬ 3113 ≤ d.site.pc := by omega
  have h5 := (warp_eq5_iff g).mp hr
  have h6 : ¬ tid g < 128 := by omega
  have h7 : ¬ tid g < 160 := by omega
  simp only [tileNum, h3, h4, h6, h7, ↓reduceIte]

/-! ### The events left, by instruction -/

theorem leftNum_startup {d : D} (h : d.site.pc < 387) :
    leftNum P g d = 2305 + 3100 * tiles (P.length (seqOf P g)) + Startup.leftOf P g d := by
  simp only [leftNum, h, ↓reduceIte]

theorem leftNum_conversion {d : D} (h1 : 387 ≤ d.site.pc) (h2 : d.site.pc < 622) :
    leftNum P g d = 2130 + 3100 * tiles (P.length (seqOf P g)) + Conversion.leftOf g d := by
  have h3 : ¬ d.site.pc < 387 := by omega
  simp only [leftNum, h3, h2, ↓reduceIte]

theorem leftNum_carry {d : D} (h1 : 622 ≤ d.site.pc) (h2 : d.site.pc < 1402) :
    leftNum P g d = 727 + 3100 * tiles (P.length (seqOf P g)) + CarryLoad.leftOf d := by
  have h3 : ¬ d.site.pc < 387 := by omega
  have h4 : ¬ d.site.pc < 622 := by omega
  simp only [leftNum, h3, h4, h2, ↓reduceIte]

theorem leftNum_loop {d : D} (h1 : 1402 ≤ d.site.pc) (h2 : d.site.pc < 3113) :
    leftNum P g d = 723 + loopLeft P g d := by
  have h3 : ¬ d.site.pc < 387 := by omega
  have h4 : ¬ d.site.pc < 622 := by omega
  have h5 : ¬ d.site.pc < 1402 := by omega
  simp only [leftNum, h3, h4, h5, h2, ↓reduceIte]

theorem leftNum_epilogue {d : D} (h : 3113 ≤ d.site.pc) : leftNum P g d = 3836 - d.site.pc := by
  have h3 : ¬ d.site.pc < 387 := by omega
  have h4 : ¬ d.site.pc < 622 := by omega
  have h5 : ¬ d.site.pc < 1402 := by omega
  have h6 : ¬ d.site.pc < 3113 := by omega
  simp only [leftNum, h3, h4, h5, h6, ↓reduceIte]

theorem loopLeft_compute {d : D} (hr : tid g < 128) : loopLeft P g d = Compute.leftOf P g d := by
  simp only [loopLeft, hr, ↓reduceIte]

theorem loopLeft_producer {d : D} (hr : warp g = 4) :
    loopLeft P g d = Producer.leftOf P g d := by
  obtain ⟨h5, h6⟩ := (warp_eq4_iff g).mp hr
  have h7 : ¬ tid g < 128 := by omega
  simp only [loopLeft, h6, h7, ↓reduceIte]

theorem loopLeft_store {d : D} (hr : warp g = 5) :
    loopLeft P g d = Store.leftOf P g d := by
  have h5 := (warp_eq5_iff g).mp hr
  have h6 : ¬ tid g < 128 := by omega
  have h7 : ¬ tid g < 160 := by omega
  simp only [loopLeft, h6, h7, ↓reduceIte]

/-- **The events left at the entry state of a tile loop** (the state at the `bar.sync 0` of
instruction 1402), whatever the role: at most `4 + 3100 T`. -/
theorem loopLeft_entry {d : D} (hs : d.site = .bar 5) :
    loopLeft P g d ≤ 4 + 3100 * tiles (P.length (seqOf P g)) := by
  have hpc : d.site.pc ≤ 1402 := by rw [hs]; decide
  unfold loopLeft
  split_ifs with h1 h2
  · simp only [Compute.leftOf, hpc, ↓reduceIte, Compute.tilesOf]
    omega
  · simp only [Producer.leftOf, hs, Producer.tilesOf]
    split_ifs <;> omega
  · simp only [Store.leftOf, hs, Store.partEv, tiles]
    split_ifs <;> omega

end Progress

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The carry registers before the first tile and after the last

A compute thread (a thread with index below 128 in its thread block of 192 threads) holds 128
entries of the 128 x 128 state of its block in 128 data registers, its *carry registers*,
across the tile loop. The value induction over the tiles (`Proof/Values/TileClaim.lean`) says
what these registers hold inside the loop. This file proves the two facts at the ends of the
loop that connect it to the rest of the kernel:

* `tileBase` (the field `base` of `Values.TileHyps`, the base case of the induction): when a
  compute thread arrives at the first `ldmatrix` of the first tile (the site `matrixLoad 0`,
  having made no warp matrix event), its carry registers hold the initial state of its block,
  in the form the induction uses (the register table of ordinal 0 on the real arrays of
  tile 0).
* `finalCarries` (`Values.Ends.FinalCarries`): at the first of the 128 final stores (the site
  `store 18`, instruction 3132) the carry registers hold the state after the last token of the
  block's sequence. For a sequence with at least one tile this is the conclusion of the
  induction at the exit of the loop (`Values.TileClaim.exit`); for an empty sequence it is the
  initial state, which the thread still holds.

## Words

A *site* is an instruction of the kernel at which a thread makes an event; the state of the
generated thread machine (`Proof/Thread/`) is `d = ⟨site, w, p, x⟩`: the site the thread is
at, its integer registers `w`, its predicates `p`, and its *data slots* `x` (the values of the
data registers by register id, which the machine does not interpret). The carry registers are
128 of the data slots, with ids from 2118 to 2245. `stateAt (code L) X g k = some (some d)`
says that `d` is the state of the machine of thread `g` before position `k` of its trace
(event number `k`) in the execution `X`: a *followed* state. `ordinal X g k` is the number of
warp matrix events of the thread before position `k`. `tid g` is the index of thread `g` in
its block (`g % L.block`, and the block has 192 threads).

## The path of a compute thread around the tile loop

Before the loop: the 128 carry loads, the proxy fence at instruction 1401 (site
`fenceProxy 1`), the `bar.sync 0` at 1402 (site `bar 5`), then per tile a poll of the "empty"
mbarrier of the tile's output buffer (2144, site `mbarWait 7`), a poll of the "full" mbarrier
of its input buffer (2186, site `mbarWait 8`) and the first `ldmatrix` (2194, `matrixLoad 0`).
After the last tile, or directly from 1402 when the sequence has no token: the `bar.sync 0` at
3113 (site `bar 7`), then the first final store (3132, `store 18`).

## The proof

1. **Frame lemmas** (`frame_fence`, `frame_bar5`, `frame_pollE`, `frame_pollF`, `frame_row`,
   `frame_bar7`): the transition function of the machine at each of the six control sites of
   the path leaves the carry registers as they are. Five of them leave all data slots
   unchanged; the transition of `bar 7` runs the pointer arithmetic of the first final store,
   which writes three pointer registers (ids 2896, 2897, 2901) and no slot below 2246.
2. **Where the thread is.** The chain of the phases (`Assembly/Stage.lean: stage`) says in
   which phase a followed state is, with the history of the earlier phases:
   * the state at 1402 is the entry state of the Compute phase, and the state one position
     before it is at the fence 1401 (the last position of the CarryLoad phase);
   * the invariant of the Compute phase counts the events since 1402 (`Compute.counted`; a
     failed poll is not counted), so a state with at most three counted events is at 1402, at
     one of the two polls of tile 0 or at its first `ldmatrix`;
   * the exit state of the Compute phase is at 3113 with `182 * tiles` matrix events, and the
     state at the first final store is one position later (`Epilogue.InvW`).
3. **The values.** At the fence 1401 the carries hold the initial state
   (`Values.Ends.carries_initial`); the frame lemmas carry this to the first `ldmatrix`
   (`base_at`) and, for an empty sequence, to 3113 (`exit_empty`). For a sequence with tiles,
   `Values.TileClaim.exit` gives the table of ordinal 0 on the arrays of entry `tiles` of the
   family at the first visit of 3113, which is the exit state (`exit_tiles`); these arrays
   carry the final state (`Values.tileInputs_last`). `frame_bar7` carries either to 3132.

`Values.Ends.carriesHold_iff_holds` translates between "the carry registers hold the state
`S`" (`CarriesHold`) and the induction's register table of ordinal 0.

## Hypotheses of the two final theorems

The precondition `Pre P L mem0`, consistency of the execution, and the two contracts of the
value ends that `carries_initial` takes: `Values.Ends.CarryRef L X` (where the carry loads are
and what they read: the CarryLoad phase, `Ref/CarryLoad/CarryRef.lean: carryRef_of`) and
`Values.Ends.EarlyRead P L X` (what a read of the FP32 state buffer returns before the tile
loop: the protocol layer's read-back, `Values/Ends/Contract.lean: earlyRead`). `finalCarries`
also takes the conclusion of the induction, `Values.TileClaim P L mem0 X`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.TileEnds
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Values (Followed TileClaim tableAt blockInputs)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (CarryRef EarlyRead CarriesHold carryReg
  initState finalState finalSite)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : ℕ}

/-! ## The frame: the control sites leave the carry registers as they are -/

/-- Two equal followed states are the same state (in the direction `subst` wants). -/
theorem some_some_inj {α : Type} {a b : α} (h : some (some a) = some (some b)) : b = a :=
  (Option.some.inj (Option.some.inj h)).symm

/-- A transition that continues under a condition and is a state: the condition holds and the
transition is that state. -/
theorem under_eq_some {α : Type} {Q : Prop} {o : Option (Option α)} {d' : α}
    (h : under Q o = some (some d')) : Q ∧ o = some (some d') := by
  by_cases hQ : Q
  · rw [under_pos hQ] at h
    exact ⟨hQ, h⟩
  · rw [under_neg hQ] at h
    cases h

/-- **The proxy fence at 1401** leaves every data slot unchanged. -/
theorem frame_fence {d d' : D} {e : Event} (hs : d.site = .fenceProxy 1)
    (hn : Thread.next L g d e = some (some d')) : d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_fenceProxy_1] at hn
  obtain rfl := some_some_inj hn
  rfl

private theorem after_bar_5_x (d : D) : (after_bar_5 L g d).x = d.x := by
  unfold after_bar_5 tail_2117 tail_2949 tail_1412 tail_1436
  dsimp only
  split_ifs <;> rfl

/-- **The `bar.sync 0` at 1402** leaves every data slot unchanged. -/
theorem frame_bar5 {d d' : D} {e : Event} (hs : d.site = .bar 5)
    (hn : Thread.next L g d e = some (some d')) : d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_bar_5] at hn
  obtain rfl := some_some_inj hn
  exact after_bar_5_x _

private theorem after_mbarWait_7_x (d : D) (ok : Bool) : (after_mbarWait_7 L g d ok).x = d.x := by
  unfold after_mbarWait_7
  dsimp only
  split_ifs <;> rfl

private theorem after_mbarWait_8_x (d : D) (ok : Bool) : (after_mbarWait_8 L g d ok).x = d.x := by
  unfold after_mbarWait_8
  dsimp only
  split_ifs <;> rfl

/-- **The poll at 2144** (of the "empty" mbarrier of the output buffer), failed or successful,
leaves every data slot unchanged. -/
theorem frame_pollE {d d' : D} {e : Event} (hs : d.site = .mbarWait 7)
    (hn : Thread.next L g d e = some (some d')) : d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_mbarWait_7] at hn
  split at hn
  · obtain rfl := some_some_inj hn
    exact after_mbarWait_7_x _ _
  · cases hn

/-- **The poll at 2186** (of the "full" mbarrier of the input buffer), failed or successful,
leaves every data slot unchanged. -/
theorem frame_pollF {d d' : D} {e : Event} (hs : d.site = .mbarWait 8)
    (hn : Thread.next L g d e = some (some d')) : d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_mbarWait_8] at hn
  split at hn
  · obtain rfl := some_some_inj hn
    exact after_mbarWait_8_x _ _
  · cases hn

/-- **The row read of the first `ldmatrix`** (2194, first event) leaves every data slot
unchanged: the machine only remembers the row in its site. -/
theorem frame_row {d d' : D} {e : Event} (hs : d.site = .matrixLoad 0)
    (hn : Thread.next L g d e = some (some d')) : d'.x = d.x := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_matrixLoad_0] at hn
  obtain ⟨a, bs, -, hf⟩ := Compute.rdNext_some hn
  obtain rfl := Compute.ldRow_some hf
  rfl

/-- **The `bar.sync 0` at 3113** leaves every data slot below 2246 unchanged, the 128 carry
registers among them: for a compute thread the transition runs the pointer arithmetic of the
first final store (instructions 3115 to 3131), which writes the pointer slots 2896, 2897 and
2901 only; for the other threads it writes no data slot. -/
theorem frame_bar7 {d d' : D} {e : Event} (hs : d.site = .bar 7)
    (hn : Thread.next L g d e = some (some d')) : ∀ r < 2246, d'.x r = d.x r := by
  obtain ⟨s, w, p, x⟩ := d
  cases hs
  rw [next_bar_7] at hn
  unfold after_bar_7 at hn
  dsimp only at hn
  split at hn
  · obtain rfl := some_some_inj hn
    exact fun _ _ => rfl
  · unfold tail_3126 at hn
    obtain ⟨-, hn⟩ := under_eq_some hn
    unfold tail_3127 at hn
    obtain ⟨-, rfl⟩ := across_eq_some hn
    intro r hr
    dsimp only
    have hr1 : ∀ V, r ∉ (Run.r3127_facts1 V).map Prod.fst := by
      intro V hm
      have hm' : r ∈ [2897, 2901] := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      omega
    rw [valueEx_of_not_mem (hr1 _), Values.Ends.valueEx_ne (by omega)]

/-! ## Along a trace -/

/-- The thread layer's contract, from the precondition and consistency. -/
theorem followedOf (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    Followed L mem0 X :=
  ⟨by rw [hpre.block], hX, fun _ h => Thread.sound hpre h, tracked hpre hX⟩

/-- A position beyond the end of a thread's trace has the state after its last event. -/
theorem at_min {k : ℕ} {d : D} (hσ : stateAt (code L) X g k = some (some d)) :
    stateAt (code L) X g (min k (X.tr g).length) = some (some d) := by
  rcases Nat.le_total k (X.tr g).length with hk | hk
  · rw [Nat.min_eq_left hk]
    exact hσ
  · rw [Nat.min_eq_right hk, ← stateAt_of_le hk]
    exact hσ

/-- The number of matrix events does not decrease along a trace. -/
theorem ordinal_mono {i k : ℕ} (h : i ≤ k) : ordinal X g i ≤ ordinal X g k :=
  (List.take_prefix_take_left h).sublist.countP_le

/-- A position beyond the end of a thread's trace has the matrix events of the whole trace. -/
theorem ordinal_min (k : ℕ) : ordinal X g (min k (X.tr g).length) = ordinal X g k := by
  rcases Nat.le_total k (X.tr g).length with hk | hk
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right hk]
    simp only [ordinal, List.take_of_length_le hk, List.take_of_length_le (Nat.le_refl _)]

/-- The number of counted events since a position does not decrease along a trace. -/
theorem counted_mono {j0 i k : ℕ} (h : i ≤ k) :
    Compute.counted X g j0 i ≤ Compute.counted X g j0 k :=
  ((List.take_prefix_take_left h).sublist.drop j0).countP_le

/-- An unlaunched thread makes no event. -/
theorem tr_nil (hX : Consistent L kernel Assumptions.all mem0 X) (hg : ¬ g < L.threads) :
    X.tr g = [] := by
  by_contra h
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil h
  refine hg (lt_of_get hX (g := g) (k := 0) (e := e) ?_)
  show (X.tr g)[0]? = some e
  rw [he]
  rfl

/-- **A followed state beyond the startup is a state of a launched thread**: the machine of an
unlaunched thread stays in its initial state, which is at an instruction of the startup. -/
theorem launched_of_site (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) {k : ℕ} {d : D}
    (hσ : stateAt (code L) X g k = some (some d)) (hpc : 384 < d.site.pc) : g < L.threads := by
  by_contra hg
  have hnil := tr_nil hX hg
  have h0 : stateAt (code L) X g k = stateAt (code L) X g 0 := by
    rw [stateAt_of_le (k := k) (by rw [hnil]; exact Nat.zero_le _), hnil]
    rfl
  have hi : (code L g).init = init L g := by with_reducible rfl
  rw [h0, stateAt_zero, hi] at hσ
  have hd : init L g = d := Option.some.inj (Option.some.inj hσ)
  have hle := pc_startup (Startup.invE_init (X := X) (g := g) hpre).inv
  rw [hd] at hle
  exact absurd (Nat.lt_of_lt_of_le hpc hle) (Nat.lt_irrefl _)

/-! ## Before the first tile -/

/-- **At the entry of the Compute phase the carries hold the initial state.** The entry state
of a compute thread (the state at the `bar.sync 0` of instruction 1402, before its event) is
the successor of the state at the proxy fence 1401, where the 128 carry loads are complete
(`Values.Ends.carries_initial`); the fence changes no data slot. -/
theorem entry_carries (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : CarryRef L X) (hrd : EarlyRead P L X) (hg : g < L.threads) (hc : tid g < 128)
    {j0 : ℕ} {s0 : D} (past : CarryLoadDone P L X g j0 s0) (hj0 : j0 ≤ (X.tr g).length) :
    CarriesHold (initState P (g / L.block)) (g % L.block) s0.x := by
  have F := followedOf hpre hX
  obtain ⟨j1, s1, -, hlen, hall⟩ := past.entry
  have hl : CarryLoad.len g = 129 := by simp only [CarryLoad.len, hc, ↓reduceIte]
  rw [hl] at hlen
  obtain ⟨sf, hσf⟩ := Values.Ends.state_before F hg past.state (show j0 - 1 ≤ j0 by omega)
  obtain ⟨pos, hr, -, hk⟩ := hall (j0 - 1) sf (by omega) (by omega) hσf
  have hsite : sf.site = .fenceProxy 1 := by
    cases pos with
    | ld j =>
      have hj := j.isLt
      have hd : CarryLoad.done g (.ld j) = j.val := rfl
      omega
    | fence => exact hr.site
  obtain ⟨e, he⟩ := Values.Ends.get_of_lt_length (X := X) (g := g) (k := j0 - 1) (by omega)
  have hσ0 : stateAt (code L) X g (j0 - 1 + 1) = some (some s0) := by
    rw [show j0 - 1 + 1 = j0 by omega]
    exact past.state
  have hx := frame_fence hsite (Values.Ends.next_some he hσf hσ0)
  have hb : L.sharedBase % 32 = 0 := by
    have h1 := hpre.sharedBase
    have h2 := hpre.sharedAlignment
    omega
  have hcar := Values.Ends.carries_initial F R hrd hb
    (by rw [block_mod hpre]; exact hc) (show j0 - 1 ≤ (X.tr g).length by omega) hσf hsite
  rw [hx]
  exact hcar

/-- **From the entry of the Compute phase to the first `ldmatrix`, no data slot changes.**
`s0` is the entry state at position `j0`; every state from `j0` to before `k` is a state of
the phase's invariant; at most three counted events lie between `j0` and `k`. Then every state
between the two has the data slots of the entry: it is at the `bar.sync 0` of 1402, at one of
the two polls of tile 0 or at the row read of its first `ldmatrix`, and the transitions of
these four sites keep the data slots. -/
theorem early_frame (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {j0 k : ℕ} {s0 : D} (h0 : At (code L) X g j0 s0)
    (hall : ∀ i si, j0 ≤ i → i < k → At (code L) X g i si → Compute.Inv P L X g j0 i si)
    (hk : k ≤ (X.tr g).length) (hcnt : Compute.counted X g j0 k ≤ 3) :
    ∀ n s, j0 + n ≤ k → At (code L) X g (j0 + n) s → s.x = s0.x := by
  have F := followedOf hpre hX
  intro n
  induction n with
  | zero =>
    intro s _ hσ
    rw [Nat.add_zero] at hσ
    obtain rfl := some_some_inj (h0.symm.trans hσ)
    rfl
  | succ n ih =>
    intro s' hle hσ'
    obtain ⟨e, he⟩ := Values.Ends.get_of_lt_length (X := X) (g := g) (k := j0 + n) (by omega)
    obtain ⟨s, hσ⟩ := Values.Ends.state_before F hg hσ' (Nat.le_succ (j0 + n))
    have hx := ih s (by omega) hσ
    have hn := Values.Ends.next_some he hσ hσ'
    obtain ⟨pos, hR, -, -, hc⟩ := hall (j0 + n) s (by omega) (by omega) hσ
    have hle3 : pos.idx ≤ 3 := by
      rw [← hc]
      exact (counted_mono (by omega)).trans hcnt
    rw [← hx]
    cases pos with
    | entry => exact frame_bar5 hR.site hn
    | tile t m =>
      have hm : 1 + 268 * t + m ≤ 3 := hle3
      obtain rfl : t = 0 := by omega
      have hm2 : m ≤ 2 := by omega
      have hat : (Compute.skOf m).At s.site := hR.site
      interval_cases m
      · exact frame_pollE hat hn
      · exact frame_pollF hat hn
      · exact frame_row hat hn

/-- **The base case at one state**: a followed state of a launched thread at the first
`ldmatrix` of the tile loop, with no matrix event before it, holds the initial state of its
block in its carry registers. -/
theorem base_at (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : CarryRef L X) (hrd : EarlyRead P L X) (hg : g < L.threads) {k : ℕ} {d : D}
    (ho : ordinal X g k = 0) (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = .matrixLoad 0) :
    CarriesHold (initState P (g / L.block)) (g % L.block) d.x := by
  -- a position within the trace
  have hσ' := at_min hσ
  have ho' : ordinal X g (min k (X.tr g).length) = 0 := by rw [ordinal_min]; exact ho
  have hkl : min k (X.tr g).length ≤ (X.tr g).length := Nat.min_le_right _ _
  generalize min k (X.tr g).length = k' at hσ' ho' hkl
  -- the state is in the Compute phase
  have hpc : d.site.pc = 2194 := by rw [hs]; rfl
  obtain ⟨hc, j0, s0, past, hj, hin, hI⟩ :=
    (stage hpre hX hg hkl hσ').of_pc_compute (by omega) (by omega)
  obtain ⟨pos, hR, hled, -, hcnt⟩ := hI
  cases pos with
  | entry =>
    have h5 : d.site = .bar 5 := hR.site
    rw [hs] at h5
    cases h5
  | tile t n =>
    -- position 2 of tile 0
    have hn : n = 2 := by
      rw [Compute.pos_of_site (k := .ld 0) hR.facts.pos hR.site (by rw [hs]; rfl)]
      decide
    subst hn
    have hm : ordinal X g k' = 182 * t + Compute.matOf 2 := congrArg Compute.Led.mats hled
    have hm0 : Compute.matOf 2 = 0 := by decide
    obtain rfl : t = 0 := by omega
    -- no exit of the phase before `k'`: after it the thread is in the epilogue
    have hall : ∀ i si, j0 ≤ i → i < k' → At (code L) X g i si →
        Compute.Inv P L X g j0 i si := by
      intro i si hji hik hσi
      rcases Compute.inv_at hpre hX hg past.state hin hji (by omega) hσi with
        h | ⟨j, s1, -, hj1, hσ1, hout⟩
      · exact h
      · have := (pc_epilogue (Epilogue.epilogue_weak hpre hX hg hσ1
          (Epilogue.in_of_compute hout) (by omega) hkl hσ')).1
        omega
    have hc3 : Compute.counted X g j0 k' ≤ 3 := by
      rw [hcnt]
      exact Nat.le_refl 3
    have hx := early_frame hpre hX hg past.state hall hkl hc3 (k' - j0) d (by omega)
      (by rw [show j0 + (k' - j0) = k' by omega]; exact hσ')
    rw [hx]
    exact entry_carries hpre hX R hrd hg hc past (by omega)

/-! ## After the last tile -/

/-- The position of the epilogue at the site of the first final store. -/
theorem pos_of_final {pos : Epilogue.Pos} (h : finalSite 0 = pos.site) : pos = .st 0 := by
  cases pos <;> simp only [finalSite, Epilogue.Pos.site, Site.store.injEq, Fin.mk.injEq,
    reduceCtorEq] at h
  congr 1
  exact Fin.ext (by simpa using h.symm)

/-- **The exit of the tile loop of an empty sequence**: the thread went from the `bar.sync 0`
of 1402 directly to the one of 3113, and still holds the initial state, which is the final
state of a sequence without tokens. -/
theorem exit_empty (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : CarryRef L X) (hrd : EarlyRead P L X) (hg : g < L.threads) (hc : tid g < 128)
    {j0 j1 : ℕ} {s0 s1 : D} (past : CarryLoadDone P L X g j0 s0) (hσ1 : At (code L) X g j1 s1)
    (hout : Compute.Out P L X g j0 j1 s1)
    (hall : ∀ i si, j0 ≤ i → i < j1 → At (code L) X g i si → Compute.Inv P L X g j0 i si)
    (hj1 : j1 ≤ (X.tr g).length) (hT : Compute.tilesOf P g = 0) :
    CarriesHold (initState P (g / L.block)) (g % L.block) s1.x := by
  obtain ⟨-, -, hj, hcnt⟩ := hout
  have hc3 : Compute.counted X g j0 j1 ≤ 3 := by
    rw [hcnt, hT]
    decide
  have hx := early_frame hpre hX hg past.state hall hj1 hc3 (j1 - j0) s1 (by omega)
    (by rw [show j0 + (j1 - j0) = j1 by omega]; exact hσ1)
  rw [hx]
  exact entry_carries hpre hX R hrd hg hc past (by omega)

/-- **The exit of the tile loop is the first visit of the `bar.sync 0` of 3113**: an earlier
followed state with the same number of matrix events, at least 182, is a state of the Compute
phase's invariant (no position of which is at that site) or precedes the phase (where the
thread has made no matrix event). -/
theorem exit_first {j0 j1 k' : ℕ} {s0 d' : D} (hin : Compute.In P L X g j0 s0)
    (hall : ∀ i si, j0 ≤ i → i < j1 → At (code L) X g i si → Compute.Inv P L X g j0 i si)
    (hk' : k' ≤ j1) (hσ' : At (code L) X g k' d') (hs' : d'.site = .bar 7)
    (ho : 1 ≤ ordinal X g k') : k' = j1 := by
  by_contra hne
  rcases Nat.lt_or_ge k' j0 with hlt | hge
  · have h0 : ordinal X g j0 = 0 := congrArg Compute.Led.mats hin.2
    have := ordinal_mono (X := X) (g := g) hlt.le
    omega
  · obtain ⟨pos, hR, -⟩ := hall k' d' hge (by omega) hσ'
    exact hR.ne_bar7 hs'

/-- **A sequence without tiles ends in its initial state**: the real arrays of entry 0 of the
family of a block carry the initial state (`Values.tileInputs_first`) and, when the sequence
has no tile, the final state (`Values.tileInputs_last`). The launch memory `mem0` only names
the family. -/
theorem final_eq_init (mem0 : Mem0) {c : ℕ} (hT : tiles (P.length (c % P.sequences)) = 0) :
    finalState P c = initState P c := by
  funext v k
  have h1 := Values.tileInputs_last P mem0 (c % P.sequences) (c / P.sequences) k.isLt v.isLt
  have h2 := Values.tileInputs_first P mem0 (c % P.sequences) (c / P.sequences) k.isLt v.isLt
  rw [hT] at h1
  exact h1.symm.trans h2

/-- **The exit of the tile loop of a sequence with tiles**: at the exit state (the state at
the `bar.sync 0` of 3113 that the Compute phase's exit condition describes) the carries hold
the state after the last token. The value induction gives the register table of ordinal 0 on
the arrays of entry `tiles` of the block's family at the first visit of that site
(`Values.TileClaim.exit`); the exit state is that first visit (`exit_first`), and these arrays
carry the final state (`Values.tileInputs_last`). Thread `g` is lane `l` of warp `w` of block
`c`. -/
theorem exit_tiles (hpre : Pre P L mem0) (T : TileClaim P L mem0 X) {c w l : ℕ}
    (hc : c < L.grid) (hw : w < 4) (hl : l < 32) (hgc : g = c * L.block + 32 * w + l)
    {j0 j1 : ℕ} {s0 s1 : D} (hin : Compute.In P L X g j0 s0) (hσ1 : At (code L) X g j1 s1)
    (hout : Compute.Out P L X g j0 j1 s1)
    (hall : ∀ i si, j0 ≤ i → i < j1 → At (code L) X g i si → Compute.Inv P L X g j0 i si)
    (hT : 0 < Compute.tilesOf P g) :
    CarriesHold (finalState P (g / L.block)) (g % L.block) s1.x := by
  have hb := hpre.block
  obtain ⟨hx, hled, -, -⟩ := hout
  have ho : ordinal X g j1 = 182 * Compute.tilesOf P g := congrArg Compute.Led.mats hled
  -- the conclusion of the induction, for the thread `g`
  have hE : ∀ k d, stateAt (code L) X g k = some (some d) → d.site = .bar 7 →
      1 ≤ ordinal X g k / 182 → ∃ k' ≤ k, ∃ d', stateAt (code L) X g k' = some (some d') ∧
        d'.site = .bar 7 ∧ ordinal X g k' = ordinal X g k ∧
        (tableAt 0).Holds (blockInputs P mem0 c (ordinal X g k / 182)) w l d'.x := by
    subst hgc
    exact T.exit hc hw hl
  obtain ⟨k', hk', d', hσ', hs', ho', hH⟩ := hE j1 s1 hσ1 hx.site (by rw [ho]; omega)
  obtain rfl : j1 = k' := (exit_first hin hall hk' hσ' hs' (by rw [ho', ho]; omega)).symm
  obtain rfl := some_some_inj (hσ1.symm.trans hσ')
  -- the block, the warp and the lane of `g`
  have hgc' : g = c * 192 + 32 * w + l := by rw [hgc, hb]
  have hq : g / 192 = c := by omega
  have hr : g % 192 = 32 * w + l := by omega
  have hdiv : ordinal X g j1 / 182 = tiles (P.length (c % P.sequences)) := by
    rw [ho, Nat.mul_div_cancel_left _ (by decide)]
    show tiles (P.length (g / 192 % P.sequences)) = _
    rw [hq]
  rw [hdiv] at hH
  rw [hb, hq, hr]
  refine (Values.Ends.carriesHold_iff_holds (S := finalState P c) (tid := 32 * w + l)
    (val := d'.x) (by omega) (x := blockInputs P mem0 c (tiles (P.length (c % P.sequences))))
    (fun k ch hk hch =>
      Values.tileInputs_last P mem0 (c % P.sequences) (c / P.sequences) hk hch)).mpr ?_
  rw [show (32 * w + l) / 32 = w by omega, show (32 * w + l) % 32 = l by omega]
  exact hH

/-- **The final carries at one state**: a followed state of a compute thread at the first
final store holds the state after the last token of its block's sequence in its carry
registers. The state is the successor of the exit state of the tile loop (the epilogue's
invariant puts it one position after the `bar.sync 0` of 3113), whose carries are known
(`exit_tiles`, `exit_empty`), and the transition of that barrier keeps them (`frame_bar7`).
Thread `g` is lane `l` of warp `w` of block `c`. -/
theorem final_at (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : CarryRef L X) (hrd : EarlyRead P L X) (T : TileClaim P L mem0 X) {c w l : ℕ}
    (hc : c < L.grid) (hw : w < 4) (hl : l < 32) (hgc : g = c * L.block + 32 * w + l)
    (hg : g < L.threads) {k : ℕ} {d : D} (hσ : stateAt (code L) X g k = some (some d))
    (hs : d.site = finalSite 0) :
    CarriesHold (finalState P (g / L.block)) (g % L.block) d.x := by
  have hb := hpre.block
  have hct : tid g < 128 := by
    unfold tid
    rw [hgc, hb]
    omega
  -- a position within the trace
  have hσ' := at_min hσ
  have hkl : min k (X.tr g).length ≤ (X.tr g).length := Nat.min_le_right _ _
  generalize min k (X.tr g).length = k' at hσ' hkl
  -- the state is in the epilogue, one position after the exit state of the tile loop
  have hpc : d.site.pc = 3132 := by rw [hs]; rfl
  obtain ⟨j1, s1, past, hj1, ⟨pos, hR, -, hkp, -⟩, -⟩ :=
    (stage hpre hX hg hkl hσ').of_pc_epilogue (by omega) (.inr (by omega))
  obtain rfl := pos_of_final (hs.symm.trans hR.site)
  obtain rfl : k' = j1 + 1 := hkp
  have hσ1 := past.state
  have hs1 : s1.site = .bar 7 := past.into.1.site
  obtain ⟨e, he⟩ := Values.Ends.get_of_lt_length (X := X) (g := g) (k := j1) (by omega)
  have hfr := frame_bar7 hs1 (Values.Ends.next_some he hσ1 hσ')
  -- the carries at the exit state
  have hS : CarriesHold (finalState P (g / L.block)) (g % L.block) s1.x := by
    obtain ⟨j0, s0, cld, hj0, h | h | h⟩ := past.entry
    · obtain ⟨-, hin, hout, hall⟩ := h
      rcases Nat.eq_zero_or_pos (Compute.tilesOf P g) with hT | hT
      · have h1 := exit_empty hpre hX R hrd hg hct cld hσ1 hout hall (by omega) hT
        have hT' : tiles (P.length (g / L.block % P.sequences)) = 0 := by
          rw [hb]
          exact hT
        rw [final_eq_init mem0 hT']
        exact h1
      · exact exit_tiles hpre T hc hw hl hgc hin hσ1 hout hall hT
    · have := (warp_eq4_iff g).mp h.1
      omega
    · have := (warp_eq5_iff g).mp h.1
      omega
  intro j hj
  rw [hfr _ (Values.Ends.carryRow_ok hj).2.2.2.2.2.2]
  exact hS j hj

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.TileEnds

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The base case of the value induction over the tiles** (the field `base` of
`Values.TileHyps`, verbatim): for every compute warp `w < 4` of every thread block `c`, when a
lane arrives at the first `ldmatrix` of the first tile (a followed state at the site
`matrixLoad 0` with no matrix event before it), its data slots satisfy the register table of
ordinal 0 on the real arrays of tile 0 of the block: the 128 carry registers hold the binary32
payloads of the lane's entries of the initial state.

Hypotheses: the precondition, consistency, and the two contracts of the carry loads
(`Values.Ends.CarryRef`: where the loads are and what they read, from the CarryLoad phase;
`Values.Ends.EarlyRead`: what a read of the FP32 state buffer returns before the tile loop,
from the protocol layer's read-back). -/
theorem tileBase (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : Values.Ends.CarryRef L X) (hrd : Values.Ends.EarlyRead P L X) :
    ∀ c w, c < L.grid → w < 4 →
      Values.Base (L := L) (Values.blockInputs P mem0 c) w X (c * L.block + 32 * w) := by
  intro c w hc hw l hl k d ho hσ hs
  have hb := hpre.block
  have hg : c * L.block + 32 * w + l < L.threads := by
    have h1 : (c + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hc
    rw [Launch.threads]
    rw [hb] at h1 ⊢
    omega
  have hC := TileEnds.base_at hpre hX R hrd hg ho hσ hs
  rw [show (c * L.block + 32 * w + l) / L.block = c by rw [hb]; omega,
    show (c * L.block + 32 * w + l) % L.block = 32 * w + l by rw [hb]; omega] at hC
  have hH := (Values.Ends.carriesHold_iff_holds (S := Values.Ends.initState P c)
    (tid := 32 * w + l) (val := d.x) (by omega) (x := Values.blockInputs P mem0 c 0)
    (fun k ch hk hch =>
      Values.tileInputs_first P mem0 (c % P.sequences) (c / P.sequences) hk hch)).mp hC
  rw [show (32 * w + l) / 32 = w by omega, show (32 * w + l) % 32 = l by omega] at hH
  exact hH

/-- **The carries after the last tile** (`Values.Ends.FinalCarries`, the hypothesis of the
value ends' theorems about the final stores): at the first of its 128 final stores (the site
`store 18`, instruction 3132) a compute thread holds, in its 128 carry registers, the binary32
payloads of its entries of the state after the last token of its block's sequence (the initial
state when the sequence is empty).

Hypotheses: the precondition, consistency, the two contracts of the carry loads (used for a
sequence without tiles, whose final state is the initial state the thread loaded) and the
conclusion `T` of the value induction over the tiles (used for a sequence with tiles). -/
theorem finalCarries (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (R : Values.Ends.CarryRef L X) (hrd : Values.Ends.EarlyRead P L X)
    (T : Values.TileClaim P L mem0 X) : Values.Ends.FinalCarries P L X := by
  intro g k d hc hσ hs
  have hb := hpre.block
  have hg : g < L.threads := TileEnds.launched_of_site hpre hX hσ (by rw [hs]; decide)
  have hg' : g < L.grid * 192 := by
    rw [← hb]
    exact hg
  rw [hb] at hc
  exact TileEnds.final_at hpre hX R hrd T (c := g / 192) (w := g % 192 / 32)
    (l := g % 192 % 32) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg')) (by omega)
    (Nat.mod_lt _ (by decide)) (by rw [hb]; omega) hg hσ hs

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The operands of every warp-level multiply-accumulate, from the claim of the tile induction

`Top.DirectFacts.mmaOperands` (`Proof/Top/Wire.lean`; the same statement is the field
`mmaOperands` of `DataHalf`, `Ref/Assembly/DirectData.lean`) speaks of every *warp instance* of
an `mma.sync`: a thread `w` with lane 0 (`laneOf L w = 0`) such that each of the 32 threads
`w + lane` makes, as its matrix event number `n`, a multiply-accumulate at instruction `pc`
(`WarpMatrix.WarpInstance`). The conclusion of the tile induction, `Values.TileClaim.mma`, is
the same statement for the first thread `c * L.block + 32 * w'` of a *compute warp* (`w' < 4`)
of a thread block `c` (`c < L.grid`).

The step between the two: a matrix event is made only by a compute thread (a thread whose
index in its block is below 128; `Example.matrix_in_compute`, from the chain of the phases). So
the first thread of the instance is a launched compute thread with lane 0, which is the first
thread of a compute warp. The warps of the load and of the store role (indices 128 to 191) have
no matrix instance.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace TileOut

/-- **A thread that makes a matrix event and has lane 0 is the first thread of a compute warp**
of a launched thread block: `w = c * L.block + 32 * w'` with `c < L.grid` and `w' < 4`. -/
theorem warp_of_matrix (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {w k : ℕ} {e : Event} (he : X.get (w, k) = some e) (hm : isMatrix e = true)
    (hlane : laneOf L w = 0) :
    w / L.block < L.grid ∧ w % L.block / 32 < 4 ∧
      w = w / L.block * L.block + 32 * (w % L.block / 32) := by
  have hlt : w < L.threads := Frame.lt_of_get hX he
  have htid : tid w < 128 := (Example.matrix_in_compute hpre hX he hm).1
  have hb := hpre.block
  unfold laneOf at hlane
  unfold tid at htid
  unfold Launch.threads at hlt
  rw [hb] at hlane hlt ⊢
  refine ⟨(Nat.div_lt_iff_lt_mul (by norm_num)).mpr hlt, by omega, by omega⟩

end TileOut

/-- **`DirectFacts.mmaOperands`, for every warp.** In every instance of a warp-level
multiply-accumulate the instruction is the bfloat16 `m16n8k16` form and the registers the 32
lanes contribute hold real matrices. For a compute warp this is the claim of the tile induction
(`TileClaim.mma`); no other warp has a matrix instance. -/
theorem mmaOperands (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (T : Values.TileClaim P L mem0 X) :
    ∀ w n pc s parts, laneOf L w = 0 →
      WarpMatrix.WarpInstance X w n pc (.mma s) parts →
      s = WarpMatrix.mma16 ∧ ∃ ra rb rc a b c, WarpMatrix.Operands ra rb rc a b c ∧
        ∀ l < 32, parts l = WarpMatrix.mmaParts ra rb rc l := by
  intro w n pc s parts hlane hW
  obtain ⟨j, recv, he, -⟩ := hW 0 (by omega)
  rw [Nat.add_zero] at he
  obtain ⟨hc, hw4, hw⟩ := TileOut.warp_of_matrix hpre hX he rfl hlane
  rw [hw] at hW
  exact T.mma _ _ hc hw4 n pc s parts hW

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The reference-layer contracts of the values at the ends of the tile loop, for a whole execution

The value layer of the four stretches around the tile loop (`Proof/Values/Ends/`: the conversion
loop, the carry loads, the final stores, the store path of a partial last tile) takes five
structures from the reference layer (`Values/Ends/Contract.lean`): `ConvRef`, `CarryRef`,
`FinalRef`, `StoreRef` and `StoreCtl`. Their fields speak about a followed state or an event of
ANY thread at ANY position. Each phase of the reference layer proved its share for a state that
carries the phase's invariant. This file joins the two with the case principle of the chain
(`Stage.lean`, `Sites.lean`, `Tracked.lean`): the instruction of a state, or the number of
`bar.sync 0` before an event, decides the phase the thread is in.

**Words.** A *followed state* of thread `g` at position `k` is the state `s` of the thread's
machine before the thread's `k`-th event (`Frame.stateAt (code L) X g k = some (some s)`);
`s.site` is the event instruction the machine is at and `s.site.pc` its index in the program.
A *compute thread* has index `tid g = g % L.block` below 128 in its thread block; the *store
warp* is the threads 160 to 191 of a block and its lane 0 the *store leader*. `bar0Before X
(g, k)` is the number of `bar.sync 0` events of thread `g` before position `k`. *Undefined
behaviour* is an event of kind `.ub`; `NoUb X g k` says that none of the first `k` events of
thread `g` is one.

## What is here

Helpers are in the namespace `Assembly.ValuesEnds`; the final theorems are in `Assembly`.

* `ValuesEnds.lt_threads_of_pc`: a followed state past the startup phase belongs to a launched
  thread.
* `ValuesEnds.wr_stage`, `wr_cases`: a write event fires from a followed state that is in a
  stage, at one of four families of sites (a conversion store, the row write of an `stmatrix`,
  an element store of a partial tile, a final store).
* `convRef`, `finalRef`, `carryRef`: no hypothesis besides the precondition and consistency.
  They use the exports of the Conversion phase (`Ref/Conversion/Exports.lean`), of the epilogue
  (`Ref/Epilogue/ValueEnds.lean`) and of the CarryLoad phase (`Ref/CarryLoad/CarryRef.lean`:
  `carry_load`, `carry_first`). That file's own `carryRef_of` is not used: its hypothesis
  `AtCarry` asks for the phase's invariant at every position `k` of a followed state at a carry
  site, and the invariant fixes `k` to the number of events since the entry, which fails for a
  position beyond the end of the trace of a thread that stopped at a carry site.
* `ValuesEnds.StoreOwes P L X`: what the Store phase has to prove for the store path of a
  partial last tile, in the phase's own vocabulary (one event or one followed state with the
  data of the constructor `Stage.store`). `ValuesEnds.ComputeOwes P L X`: the two facts of the
  Compute phase that this directory needs (a write of the tile loop is to shared memory; an
  access of the tile loop that covers a byte of the bfloat16 state copy is a 16-byte row).
* `ValuesEnds.storeRef_of`, `ValuesEnds.storeCtl_of`: `StoreRef` and `StoreCtl` from these two
  structures. The Store phase proves `StoreOwes` in `Ref/Store/ValuesOwes.lean`, which imports
  this file, and `ValuesEndsCompute.lean` proves `ComputeOwes`; so the final `storeRef` and
  `storeCtl` are in `ValuesEnds.lean`.
* `ValuesEnds.followed` (the thread layer's `Values.Followed`) and `ValuesEnds.earlyRead` (what
  a read of the FP32 buffer returns before the tile loop), from the protocol contracts.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before storeLeader Facts UnionFacts StoreCover Owners
  ctaTiles noEvents InStateAcc)
open PTX.Kernels.FlashKdaFwd.Proof.Values (Followed)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (ConvRef CarryRef FinalRef StoreRef StoreCtl
  EarlyRead finalSite carrySite convReg carryReg elemReg storeFullBar)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace ValuesEnds

/-! ### What two phases still owe -/

/-- **The index of an element read of the store leader's vector load** (instruction 3020, in
the store of a partial last tile): 0 at the machine's load site 177, and 1, 2, 3 at its three
continuation sites, which carry the values already read; none at every other site. -/
@[expose]
def readIdx : Site → Option Nat
  | .load j => if j.val = 177 then some 0 else none
  | .loadEl1 _ _ => some 1
  | .loadEl2 _ _ _ => some 2
  | .loadEl3 _ _ _ _ => some 3
  | _ => none

/-- **What the Compute phase owes to the values at the ends of the tile loop.** Both fields
are about an event of a launched thread `g` at a followed state `s` with the invariant of the
Compute phase (`Compute.Inv P L X g j0 k s`: the thread entered the tile loop before its event
`j0`). -/
structure ComputeOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- **A write of the tile loop is to shared memory** (it is the row write of an `stmatrix`).
  Used to tell the element stores of a partial tile, which write global memory, from the
  writes of the compute threads. -/
  wr_shared : ∀ g j0 k s pc a bs, g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → Compute.Inv P L X g j0 k s →
    X.get (g, k) = some ⟨pc, .wr a bs⟩ → a.loc.space = .shared
  /-- **An access of the tile loop that covers a byte of the bfloat16 state copy**
  (`state_acc`, window offsets 0 to 32767 of a block `c`) **is an access of a whole row**: 16
  bytes at a multiple of 16 from `shared_mem`. (The scalar loads and the other rows of the
  tile loop are in the buffer region, from offset 32768 on.) This is the hypothesis `hrow` of
  the protocol layer's read-back `StateAccFacts.acc_read`. -/
  acc_row : ∀ g j0 k s a w l c, g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → Compute.Inv P L X g j0 k s →
    X.Access (g, k) a w → a.Covers l → InStateAcc L c l →
    a.size = 16 ∧ ∃ r, a.loc.addr = L.sharedBase + 16 * r

/-- **What the Store phase owes to the values at the ends of the tile loop**, for the store
path of a partial last tile (per live row and chunk of eight value channels: the vector load
`ld.shared.v4.b32` at instruction 3020, four read events at the machine's sites `load 177`,
`loadEl1`, `loadEl2`, `loadEl3`; then eight `st.global.b16`, the sites `store 10` to
`store 17`). Every field is about a launched thread `g` and a followed state `s` at position
`k` with the invariant of the Store phase (`Store.Inv P X g k s`); where two positions are
related, the thread entered the phase before its event `k0 ≤ k` (`Store.Entered P L X g k0`).
The field `chunk` has no event at `k`, so it takes the data of the constructor `Stage.store`:
the weak invariant, and the invariant under the guard `NoUb X g k`. -/
structure StoreOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- **An element store** (`StoreCtl.elem`, and with it `StoreRef.elem`): a state at the
  `i`-th element store with an event is `4 + i` events after a followed state at the vector
  load; and if the register it stores converts to a 16-bit value, the event is the write of
  that value's bytes (the address does not fault). -/
  elem : ∀ g k0 k s e, ∀ i : Fin 8, g < L.threads → Store.Entered P L X g k0 → k0 ≤ k →
    Frame.stateAt (code L) X g k = some (some s) → Store.Inv P X g k s →
    s.site = .store ⟨10 + i.val, by omega⟩ → X.get (g, k) = some e →
    (∃ k1 d0, k = k1 + 4 + i.val ∧ Frame.stateAt (code L) X g k1 = some (some d0) ∧
      d0.site = .load 177) ∧
    ∀ v', storeValue 16 (s.x (elemReg i.val)) = .ok v' → ∃ a, e = ⟨s.site.pc, .wr a v'.toBytes⟩
  /-- **One chunk of a live row** (`StoreRef.chunk`, verbatim, for a state of the phase): at
  the vector load the thread is the store leader of its block, and there are a tile `t`, a
  row `row` of it that is a token of the sequence and a chunk `c` such that the next four
  events, where they are reads, are the four 4-byte elements of the 16 bytes at offset
  `16 row + 256 c` of the output stage of the tile, each after `t / 2 + 1` successful polls of
  the stage's "full" mbarrier, and the eight events after them, where they are writes, are the
  2-byte stores of the outputs of the channels `8 c` to `8 c + 7` of the token. -/
  chunk : ∀ g k0 k s, g < L.threads → Store.Entered P L X g k0 → k0 ≤ k →
    k ≤ (X.tr g).length → Frame.stateAt (code L) X g k = some (some s) → StoreWeak P g s →
    (NoUb X g k → Store.Inv P X g k s) → s.site = .load 177 →
    g = storeLeader L (g / L.block) ∧
    ∃ t row c, row < 16 ∧ c < 16 ∧ 16 * t + row < P.length (Values.seqOf P L g) ∧
      (∀ m < 4, ∀ pc a bs, X.get (g, k + m) = some ⟨pc, .rd a bs⟩ → a.size = 4 ∧
        a.loc = ⟨.shared, g / L.block,
          L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ ∧
        okPolls (storeFullBar L g t) ((X.tr g).take (k + m)) = t / 2 + 1) ∧
      ∀ i : Fin 8, ∀ pc a bs, X.get (g, k + 4 + i.val) = some ⟨pc, .wr a bs⟩ → a.size = 2 ∧
        ∃ v : Fin 128, v.val = 8 * c + i.val ∧
          a.loc = P.outLoc (Values.seqOf P L g) (Values.headOf P L g) (16 * t + row) v
  /-- **An element read**: a state at the `m`-th element read of the vector load (`readIdx`)
  with an event is `m` events after a followed state at the first one (the site `load 177`),
  and the events from there up to this one are reads (a load faults on its address only). -/
  reads : ∀ g k0 k s e m, g < L.threads → Store.Entered P L X g k0 → k0 ≤ k →
    Frame.stateAt (code L) X g k = some (some s) → Store.Inv P X g k s →
    readIdx s.site = some m → X.get (g, k) = some e →
    m ≤ k ∧ (∃ d0, Frame.stateAt (code L) X g (k - m) = some (some d0) ∧ d0.site = .load 177) ∧
      ∀ n ≤ m, ∃ pc a bs, X.get (g, k - m + n) = some ⟨pc, .rd a bs⟩
  /-- **No access of the phase covers a byte of the bfloat16 state copy** `state_acc` (the
  element reads are in the output buffers, the element stores in global memory). Used for the
  hypothesis `hrow` of the protocol layer's read-back `StateAccFacts.acc_read`. -/
  acc_free : ∀ g k s a w l c, g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → Store.Inv P X g k s →
    X.Access (g, k) a w → a.Covers l → ¬ InStateAcc L c l
  /-- **No tensor store of the phase writes a byte of the final state** (the stores of a full
  tile write the output array `out`, which `Pre.outputApartFinal` keeps apart from the final
  state). Used to tell the stores of the final state, which are the epilogue's. -/
  ts_out : ∀ g k s pc al sp x y z l, g < L.threads →
    Frame.stateAt (code L) X g k = some (some s) → Store.Inv P X g k s →
    X.get (g, k) = some ⟨pc, .tensorStore al sp⟩ → TensorStore.writeLoc sp x y z = some l →
    ¬ P.StateByte l

/-! ### Launched threads, and where a write is fired -/

/-- **A followed state past the startup phase belongs to a launched thread**: a thread outside
the launch has no events, so its only state is the initial one, at an instruction of the
startup phase (at most 384). -/
theorem lt_threads_of_pc (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) {k : Nat} {s : D}
    (hσ : At (code L) X g k s) (hpc : 384 < s.site.pc) : g < L.threads := by
  by_contra hn
  have h0 : (X.tr g).length = 0 := by rw [hX.outside g (by omega)]; rfl
  rw [At, Frame.stateAt_of_le (by omega), h0, Frame.stateAt_zero] at hσ
  obtain rfl : (code L g).init = s := Option.some.inj (Option.some.inj hσ)
  obtain ⟨pos, hr, -⟩ := Startup.st_init (L := L) (g := g) hpre
  have h1 := startup_pos_pc pos
  rw [← hr.site] at h1
  have h2 : (init L g).site.pc = (code L g).init.site.pc := rfl
  omega

/-- **The store sites by family**: the ten conversion stores are at instructions 388 to 620,
the eight element stores of a partial tile at 2945 to 3112, the 128 final stores after 3113. -/
theorem store_site_pc : ∀ j : Fin 146,
    (j.val < 10 ∧ 387 < (Site.store j).pc ∧ (Site.store j).pc ≤ 620) ∨
    (10 ≤ j.val ∧ j.val < 18 ∧ 2944 < (Site.store j).pc ∧ (Site.store j).pc ≤ 3112) ∨
    (18 ≤ j.val ∧ 3113 < (Site.store j).pc) := by decide +kernel

/-- The row writes of the `stmatrix` instructions are at instructions of the compute loop. -/
theorem stWr_site_pc (j : Fin 18) (row : List (Option Byte)) :
    2105 < (Site.matrixStoreWr j row).pc ∧ (Site.matrixStoreWr j row).pc ≤ 2944 := by
  have h : ∀ j : Fin 18,
      2105 < (Site.matrixStoreWr j []).pc ∧ (Site.matrixStoreWr j []).pc ≤ 2944 := by
    decide +kernel
  exact h j

/-- The vector load of the store path is at an instruction of the store leader's loop. -/
theorem load177_pc : 2944 < (Site.load 177).pc ∧ (Site.load 177).pc ≤ 3112 := by decide

/-- The register that the `j`-th conversion store writes, in the two layers' names. -/
theorem convReg_eq : ∀ j : Fin 10, convReg j.val = Conversion.nrReg j.val := by decide

/-- A followed state at a conversion load is at an instruction of the Conversion phase. -/
theorem conv_load_range {s : D} (j : Fin 10) (hs : s.site = .load ⟨21 + j.val, by omega⟩) :
    387 ≤ s.site.pc ∧ s.site.pc ≤ 621 := by
  have h := conv_load_pc j
  rw [← hs] at h
  omega

/-- A followed state at a conversion store is at an instruction of the Conversion phase. -/
theorem conv_store_range {s : D} (j : Fin 10) (hs : s.site = .store ⟨j.val, by omega⟩) :
    387 ≤ s.site.pc ∧ s.site.pc ≤ 621 := by
  have h := conv_store_pc j
  rw [← hs] at h
  omega

/-- A followed state at a carry load, or at the proxy fence after the carry loads, is at an
instruction of the CarryLoad phase. -/
theorem carry_range {s : D} {j : Nat} (hj : j ≤ 128) (hs : s.site = carrySite j) :
    621 < s.site.pc ∧ s.site.pc < 1402 := by
  rw [hs]
  rcases Nat.lt_or_ge j 128 with h | h
  · have h1 : 765 ≤ (carrySite j).pc ∧ (carrySite j).pc ≤ 1400 := carry_ld_pc ⟨j, h⟩
    omega
  · obtain rfl : j = 128 := by omega
    exact ⟨by decide, by decide⟩

/-- A followed state at a final store is at an instruction of the epilogue after its first
`bar.sync 0`. -/
theorem final_range {s : D} (j : Fin 128) (hs : s.site = finalSite j) :
    3113 < s.site.pc ∧ s.site.pc ≤ 3775 := by
  have h := epi_st_pc j
  rw [← show finalSite j = Site.store ⟨18 + j.val, by omega⟩ from rfl, ← hs] at h
  exact h

/-- A followed state at an element store of a partial tile is at an instruction of the store
leader's loop. -/
theorem elem_range {s : D} (i : Fin 8) (hs : s.site = .store ⟨10 + i.val, by omega⟩) :
    2944 < s.site.pc ∧ s.site.pc ≤ 3112 := by
  have h := store_gst_pc i
  rw [← hs] at h
  omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The site of a write event**, by family: a conversion store, the row write of an
`stmatrix`, an element store of a partial tile, or a final store (`Ref/Kinds`: a write is
fired at a store site or at the second event of an `stmatrix`). -/
theorem wr_cases {k pc : Nat} {a : Acc} {bs : List Byte} {s : D}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hσ : At (code L) X g k s) :
    (∃ j : Fin 10, s.site = .store ⟨j.val, by omega⟩) ∨
    (∃ j row, s.site = .matrixStoreWr j row) ∨
    (∃ i : Fin 8, s.site = .store ⟨10 + i.val, by omega⟩) ∨
    ∃ j : Fin 128, s.site = finalSite j := by
  rcases wr_site (sounds hpre) hX he hσ rfl with ⟨j, hs⟩ | ⟨j, row, hs⟩
  · rcases Nat.lt_or_ge j.val 10 with h | h
    · exact .inl ⟨⟨j.val, h⟩, hs⟩
    · rcases Nat.lt_or_ge j.val 18 with h' | h'
      · refine .inr (.inr (.inl ⟨⟨j.val - 10, by omega⟩, ?_⟩))
        rw [hs]
        exact congrArg Site.store (Fin.ext (by simp only; omega))
      · refine .inr (.inr (.inr ⟨⟨j.val - 18, by omega⟩, ?_⟩))
        rw [hs]
        exact congrArg Site.store (Fin.ext (by simp only; omega))
  · exact .inr (.inl ⟨j, row, hs⟩)

/-- **A write event is fired at an instruction after 387.** -/
theorem wr_pc {k pc : Nat} {a : Acc} {bs : List Byte} {s : D}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hσ : At (code L) X g k s) :
    387 < s.site.pc :=
  wr_site_ind (sounds hpre) hX he hσ rfl (P := fun t => 387 < t.pc)
    (fun j => by rcases store_site_pc j with h | h | h <;> omega)
    fun j row => by have := stWr_site_pc j row; omega

/-- **A write event fires from a followed state, which is in a stage**, at an instruction
after 387, and the number of `bar.sync 0` before it is the one of the instruction range of the
state: three up to instruction 620, four at 621, five up to 1402, six up to 3113, at least
seven after. -/
theorem wr_stage {k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    ∃ s, At (code L) X g k s ∧ Stage P L X g k s ∧ NoUb X g k ∧ 387 < s.site.pc ∧
      (s.site.pc ≤ 620 → bar0Before X (g, k) = 3) ∧
      (s.site.pc = 621 → bar0Before X (g, k) = 4) ∧
      (621 < s.site.pc → s.site.pc ≤ 1402 → bar0Before X (g, k) = 5) ∧
      (1402 < s.site.pc → s.site.pc ≤ 3113 → bar0Before X (g, k) = 6) ∧
      (3113 < s.site.pc → 7 ≤ bar0Before X (g, k)) := by
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  have hpc := wr_pc hpre hX he hσ
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := hst.bar0_bounds hub
  exact ⟨s, hσ, hst, hub, hpc, fun h => b2 (by omega) h, b3, b4, b5, fun h => (b6 h).1⟩

/-- **A write event with three `bar.sync 0` before it is an event of the Conversion phase**:
it fires from a followed state with the phase's invariant, in a thread that entered the phase
at a followed state before its event `j0`. -/
theorem conv_of_wr3 {k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hbar : bar0Before X (g, k) = 3) :
    ∃ s j0 s0, At (code L) X g k s ∧ StartupDone P L X g j0 s0 ∧ j0 ≤ k ∧
      Conversion.Inv P X g j0 k s := by
  obtain ⟨s, hσ, hst, -, hpc, -, b3, b4, b5, b6⟩ := wr_stage hpre hX he
  have h621 : s.site.pc ≤ 621 := by
    by_contra hc
    rcases Nat.lt_or_ge 1402 s.site.pc with h | h
    · rcases Nat.lt_or_ge 3113 s.site.pc with h' | h'
      · have := b6 h'
        omega
      · have := b5 h h'
        omega
    · have := b4 (by omega) h
      omega
  obtain ⟨j0, s0, past, hj, hI⟩ := hst.of_pc_conversion (by omega) h621
  exact ⟨s, j0, s0, hσ, past, hj, hI⟩

/-- **A followed state at a final store is a state of the epilogue**, of a launched thread
that entered the epilogue at or before the position. -/
theorem final_entered {k : Nat} {s : D} (j : Fin 128) (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k s) (hs : s.site = finalSite j) :
    g < L.threads ∧ ∃ k0, Epilogue.Entered P L X g k0 ∧ k0 ≤ k := by
  obtain ⟨h1, h2⟩ := final_range j hs
  have hg := lt_threads_of_pc hpre hX hσ (by omega)
  obtain ⟨j0, s0, past, hj, -, -⟩ :=
    (stage hpre hX hg hk hσ).of_pc_epilogue (by omega) (.inr h1)
  exact ⟨hg, j0, ⟨s0, past.state, past.into⟩, hj⟩

/-- **A followed state at an instruction of the store leader's loop is a state of the Store
phase**, of a launched thread that entered the phase at or before the position; its invariant
is guarded, its weak invariant is not. -/
theorem store_entered {k : Nat} {s : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k s) (h1 : 2944 < s.site.pc) (h2 : s.site.pc ≤ 3112) :
    g < L.threads ∧ ∃ k0, Store.Entered P L X g k0 ∧ k0 ≤ k ∧
      (NoUb X g k → Store.Inv P X g k s) ∧ StoreWeak P g s := by
  have hg := lt_threads_of_pc hpre hX hσ (by omega)
  obtain ⟨-, j0, s0, past, hj, hin, hI, hW⟩ := (stage hpre hX hg hk hσ).of_pc_store h1 h2
  exact ⟨hg, j0, ⟨s0, past.state, hin⟩, hj, hI, hW⟩

/-! ### The control half of the stores, field by field -/

/-- `StoreCtl.conv` for the whole execution. -/
theorem storeCtl_conv {k : Nat} {d : D} {e : Event} (j : Fin 10)
    (hσ : At (code L) X g k d) (hs : d.site = .store ⟨j.val, by omega⟩)
    (he : X.get (g, k) = some e) :
    (∃ k0 d0, k = k0 + 1 ∧ Frame.stateAt (code L) X g k0 = some (some d0) ∧
      d0.site = .load ⟨21 + j.val, by omega⟩) ∧
    ∀ v', storeValue 16 (d.x (convReg j.val)) = .ok v' →
      ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩ := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨h1, h2⟩ := conv_store_range j hs
  obtain ⟨j0, s0, past, -, hI⟩ := (stage_event hpre hX hg he hσ).1.of_pc_conversion h1 h2
  rw [convReg_eq j]
  exact Conversion.store_ctl hpre hX hg j past.state past.conversion_in hσ hI hs he

/-- `StoreCtl.final` for the whole execution. -/
theorem storeCtl_final {k : Nat} {d : D} {e : Event} (j : Fin 128)
    (hσ : At (code L) X g k d) (hs : d.site = finalSite j) (he : X.get (g, k) = some e)
    {v' : Value} (hv : storeValue 32 (d.x (carryReg j.val)) = .ok v') :
    ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩ := by
  have hk : k ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hg, k0, hE, hj⟩ := final_entered hpre hX j hk hσ hs
  exact Epilogue.final_ctl hpre hX hg hE hj hσ hs he hv

/-- `StoreCtl.elem` for the whole execution, from what the Store phase owes. -/
theorem storeCtl_elem (SO : StoreOwes P L X) {k : Nat} {d : D} {e : Event} (i : Fin 8)
    (hσ : At (code L) X g k d) (hs : d.site = .store ⟨10 + i.val, by omega⟩)
    (he : X.get (g, k) = some e) :
    (∃ k0 d0, k = k0 + 4 + i.val ∧ Frame.stateAt (code L) X g k0 = some (some d0) ∧
      d0.site = .load 177) ∧
    ∀ v', storeValue 16 (d.x (elemReg i.val)) = .ok v' →
      ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩ := by
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨h1, h2⟩ := elem_range i hs
  obtain ⟨hg, k0, hen, hj, hI, -⟩ := store_entered hpre hX (Nat.le_of_lt hlt) hσ h1 h2
  exact SO.elem g k0 k d e i hg hen hj hσ (hI (noUb_of_lt hX hlt)) hs he

/-! ### The thread layer and the reads before the tile loop -/

/-- **The thread layer's contract** `Values.Followed`: the launch has thread blocks of whole
warps, the execution is consistent, every thread's machine is sound (`Thread.sound`) and no
machine gives up (`tracked`, `Tracked.lean`). -/
theorem followed : Followed L mem0 X :=
  ⟨by rw [hpre.block], hX, sounds hpre, tracked hpre hX⟩

/-- **What a read of the FP32 buffer returns before the tile loop** (`Values.Ends.EarlyRead`):
the bytes that the sixteen tensor loads of the initial state wrote. From the protocol
contracts and the content of those loads (`Ref/Source/Fit.lean: earlyRead_init`). The
hypotheses `StateIssues` and `WriteFrame` of the sources are discharged by the assembly of the
direct facts. -/
theorem earlyRead {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) : EarlyRead P L X :=
  Source.earlyRead_init hpre hX hSI hW U F.life F.load F.store F.state F.init F.bars
    (noEvents hX) (F.syncGuarded hpre hX)

end

end ValuesEnds

open ValuesEnds

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-! ### A. The conversion loop -/

/-- **`ConvRef` for the whole execution**: a conversion load reads the four bytes of an
element of the FP32 buffer, with three `bar.sync 0` before it, and the write that follows it is
the two bytes of the same element of the bfloat16 copy; a write with three `bar.sync 0` before
it is the event after a conversion load. -/
theorem convRef : ConvRef L X where
  load := by
    intro g k d e j hσ hs he
    have hg := Frame.lt_of_get hX he
    obtain ⟨h1, h2⟩ := conv_load_range j hs
    obtain ⟨j0, s0, -, -, hI⟩ := (stage_event hpre hX hg he hσ).1.of_pc_conversion h1 h2
    exact Conversion.conv_load hpre hX hg j he hσ hI hs
  store := by
    intro g k pc a bs he hbar
    have hg := Frame.lt_of_get hX he
    obtain ⟨s, j0, s0, hσ, past, -, hI⟩ := conv_of_wr3 hpre hX he hbar
    exact (Conversion.conv_store hpre hX hg past.state past.conversion_in hσ hI he).2

/-! ### B. The carry loads -/

/-- **`CarryRef` for the whole execution**: the `j`-th carry load of a compute thread reads
the four bytes at the swizzled address of the thread's base pointer plus the `j`-th constant,
with five `bar.sync 0` before it; a compute thread at the `j`-th carry site was at the first
one `j` positions earlier. -/
theorem carryRef : CarryRef L X where
  load := by
    intro g k d e j hc hσ hs he
    have hg := Frame.lt_of_get hX he
    obtain ⟨h1, h2⟩ := carry_range (Nat.le_of_lt j.isLt) hs
    obtain ⟨j0, s0, -, -, hI⟩ := (stage_event hpre hX hg he hσ).1.of_pc_carryLoad h1 h2
    exact CarryLoad.carry_load hpre hX hg j hσ hI hs he
  first := by
    intro g k d j hc hj hk hσ hs
    obtain ⟨h1, h2⟩ := carry_range hj hs
    have hg := lt_threads_of_pc hpre hX hσ (by omega)
    obtain ⟨j0, s0, past, -, hI⟩ := (stage hpre hX hg hk hσ).of_pc_carryLoad h1 h2
    exact CarryLoad.carry_first (by rw [← block_mod hpre]; exact hc) hj past.state
      past.carryLoad_in hI hs

/-! ### C. The final stores -/

/-- **`FinalRef` for the whole execution**: a write with seven `bar.sync 0` before it is a
final store of a compute thread; the `j`-th final store writes the four bytes at the address of
the `j`-th carry; the final stores are consecutive events. -/
theorem finalRef : FinalRef L X where
  site := by
    intro g k pc a bs he hbar
    have hg := Frame.lt_of_get hX he
    obtain ⟨s, hσ, hst, -, hpc, b1, b2, b3, b4, -⟩ := wr_stage hpre hX he
    have h3113 : 3113 < s.site.pc := by
      by_contra hc
      rcases Nat.lt_or_ge 1402 s.site.pc with h | h
      · have := b4 h (by omega)
        omega
      · rcases Nat.lt_or_ge 621 s.site.pc with h' | h'
        · have := b3 h' h
          omega
        · rcases Nat.lt_or_ge s.site.pc 621 with h'' | h''
          · have := b1 (by omega)
            omega
          · have := b2 (by omega)
            omega
    obtain ⟨j0, s0, past, hj, -, -⟩ := hst.of_pc_epilogue (by omega) (.inr h3113)
    exact (Epilogue.final_site hpre hX hg ⟨s0, past.state, past.into⟩ hj he).2
  store := by
    intro g k d pc a bs j _ hσ hs he
    have hk : k ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨hg, k0, hE, hj⟩ := final_entered hpre hX j hk hσ hs
    exact Epilogue.final_store hpre hX hg hE hj hσ hs he
  first := by
    intro g k d j hk hσ hs
    obtain ⟨hg, k0, hE, hj⟩ := final_entered hpre hX j hk hσ hs
    exact Epilogue.final_first hpre hX hg hE hj hk hσ hs

/-! ### D. The store path of a partial last tile -/

/-- **`StoreRef` for the whole execution**, from what the Store phase owes (`StoreOwes`, proved
in `Ref/Store/ValuesOwes.lean`, which imports this file; `ValuesEnds.lean: storeRef` is the
statement without it) and one fact of the Compute phase (`ComputeOwes.wr_shared`): a write to
global memory is the
`(4 + i)`-th event after a state at the vector load (the writes of the conversion loop, of the
tile loop of the compute threads and of the epilogue are to shared memory); and the twelve
events of a chunk at the vector load. -/
theorem ValuesEnds.storeRef_of (SO : StoreOwes P L X) (CO : ComputeOwes P L X) :
    StoreRef P L X where
  elem := by
    intro g k pc a bs he hglob
    have hg := Frame.lt_of_get hX he
    have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨s, hσ, hst, hub, -⟩ := wr_stage hpre hX he
    rcases wr_cases hpre hX he hσ with ⟨j, hs⟩ | ⟨j, row, hs⟩ | ⟨i, hs⟩ | ⟨j, hs⟩
    · -- a conversion store writes the bfloat16 copy, in shared memory
      exfalso
      obtain ⟨h1, h2⟩ := conv_store_range j hs
      obtain ⟨j0, s0, -, -, hI⟩ := hst.of_pc_conversion h1 h2
      obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
      obtain ⟨j', u, -, rfl⟩ := hev.wr
      cases hglob
    · -- the row write of an `stmatrix`
      exfalso
      have h := stWr_site_pc j row
      rw [← hs] at h
      obtain ⟨-, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute h.1 h.2
      rw [CO.wr_shared g j0 k s pc a bs hg hσ hI he] at hglob
      cases hglob
    · obtain ⟨h1, h2⟩ := elem_range i hs
      obtain ⟨-, k0, hen, hj, hI, -⟩ := store_entered hpre hX (Nat.le_of_lt hlt) hσ h1 h2
      obtain ⟨⟨k1, d0, e1, e2, e3⟩, -⟩ := SO.elem g k0 k s _ i hg hen hj hσ (hI hub) hs he
      exact ⟨k1, d0, i, e1, e2, e3⟩
    · -- a final store writes the FP32 buffer, in shared memory
      exfalso
      obtain ⟨-, k0, hE, hj⟩ := final_entered hpre hX j (Nat.le_of_lt hlt) hσ hs
      obtain ⟨-, hloc⟩ := Epilogue.final_store hpre hX hg hE hj hσ hs he
      rw [hloc] at hglob
      cases hglob
  chunk := by
    intro g k d hσ hs
    have hpc := load177_pc
    rw [← hs] at hpc
    rcases Nat.le_total k (X.tr g).length with hk | hk
    · obtain ⟨hg, k0, hen, hj, hI, hW⟩ := store_entered hpre hX hk hσ hpc.1 hpc.2
      exact SO.chunk g k0 k d hg hen hj hk hσ hW hI hs
    · -- a position beyond the trace has the state after the last event, and no event
      have hσ' : At (code L) X g (X.tr g).length d := by
        rw [At, ← Frame.stateAt_of_le hk]
        exact hσ
      obtain ⟨hg, k0, hen, hj, hI, hW⟩ := store_entered hpre hX le_rfl hσ' hpc.1 hpc.2
      obtain ⟨hl, t, row, c, h1, h2, h3, -, -⟩ :=
        SO.chunk g k0 _ d hg hen hj le_rfl hσ' hW hI hs
      refine ⟨hl, t, row, c, h1, h2, h3, fun m _ pc a bs he => ?_, fun i pc a bs he => ?_⟩
      · have h : k + m < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
        omega
      · have h : k + 4 + i.val < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
        omega

/-- **`StoreCtl` for the whole execution**: the control half of the three families of stores
of data registers ("if the source converts to the store's width, the event is the write of its
bytes"), and where a conversion store and an element store come from. The field for the
element stores is what the Store phase owes (`ValuesEnds.lean: storeCtl` is the statement
without that hypothesis). -/
theorem ValuesEnds.storeCtl_of (SO : StoreOwes P L X) : StoreCtl L X where
  conv := fun _ _ _ _ j hσ hs he => storeCtl_conv hpre hX j hσ hs he
  final := fun _ _ _ _ j _ hσ hs he _ hv => storeCtl_final hpre hX j hσ hs he hv
  elem := fun _ _ _ _ i hσ hs he => storeCtl_elem hpre hX SO i hσ hs he

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The progress contract at one followed state: tile index, ledgers, arrival bounds, polls

The fields of `Proof/Schedule/Defs.lean: RefProgress` that speak about ONE followed state
`d` of a thread `g` (the state of its machine before its `k`-th event) and counts over its
first `k` events, for the numbers `nums P L` of `ProgressNums.lean`. Each is proved by a case
split over the phase the state is in (`Stage.lean`), with the phase's own export.

**Words.** A *followed state* at position `k` is `At (code L) X g k d`. The *stage* of a
followed state is its phase with the phase's invariant (`Stage P L X g k d`). `NoUb X g k`: none
of the first `k` events of thread `g` is undefined behaviour; the invariants of the Store phase
and of the epilogue are stated under it. `bar0Of pc` is the number of `bar.sync 0` instructions
below instruction `pc`. A *class* of events is a Boolean predicate counted along a trace.

**The generic arguments** (no phase is named in them):

* `early_before`: before a state at an instruction up to 1402 every followed state is at an
  instruction up to 1402. (The count of a thread's `bar.sync 0` grows along its trace and is
  `bar0Of` of the state's instruction: 5 at most up to 1402, 6 at least after it.)
* `early_matrix`, `early_bar8`: so a thread at an instruction up to 1402 has made no matrix
  event and no named barrier (those are fired at sites after 1402 only).
* `late_pc`: from the exit of the startup phase on, every followed state is at instruction 387
  or later (a thread that left the startup phase is not in it again).
* `coll_late`: so the shuffles and elections of a thread past the startup phase are those of
  the startup's exit: all the collective positions of its warp.
* `count_mono`: a count over a longer prefix is not smaller; lower bounds on arrivals at the
  exit of a phase hold at every later position.

Everything is in the sub-namespace `Assembly.Progress`. The section hypothesis `hub` is "no
undefined-behaviour event of the thread" (`∀ k, NoUb X g k`): the final theorem
(`Progress.lean: refProgress`) has it from its hypothesis that the execution has no
undefined-behaviour event. The lemmas that do not need it say so (`omit hub`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress
open PTX PTX.Proof PTX.PCC PTX.V5.Progress
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses loadLeader storeLeader bar0Pcs ctaTiles)
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls kindCls siteCls_kind matBefore
  matBefore_eq bar0Of bar8Of collOf collPcs roundOf pollerOf coll_pc matrix_pc_range collAll
  matrixSites_all)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Generic facts -/

/-- **A position beyond a thread's trace has the state and the events of the last position**:
a fact about a followed state and the events before it need only be proved up to the length of
the trace. -/
theorem clamp {k : Nat} {d : D} (hσ : At (code L) X g k d) :
    ∃ K, K ≤ (X.tr g).length ∧ At (code L) X g K d ∧ (X.tr g).take k = (X.tr g).take K := by
  rcases Nat.le_total k (X.tr g).length with hk | hk
  · exact ⟨k, hk, hσ, rfl⟩
  · refine ⟨(X.tr g).length, le_rfl, ?_, ?_⟩
    · rw [At, ← Frame.stateAt_of_le hk]
      exact hσ
    · rw [List.take_of_length_le hk, List.take_length]

/-- A count over a longer prefix of a trace is not smaller. -/
theorem count_mono (c : Event → Bool) (l : List Event) {j k : Nat} (h : j ≤ k) :
    (l.take j).countP c ≤ (l.take k).countP c :=
  (List.take_sublist_take_left h).countP_le

/-- More instructions below a later instruction. -/
theorem bar0Of_mono {p p' : Nat} (h : p ≤ p') : bar0Of p ≤ bar0Of p' :=
  (List.monotone_filter_right _ fun a ha => by
    simp only [decide_eq_true_eq] at ha ⊢
    omega).length_le

theorem bar0Of_1402 : bar0Of 1402 = 5 := by decide

theorem bar0Of_1403 : bar0Of 1403 = 6 := by decide

/-- A site of the class of the warp collectives is an election or a shuffle. -/
theorem coll_site {s : Site} (h : siteCls s = .coll) :
    (∃ j, s = .elect j) ∨ ∃ j, s = .shfl j := by
  cases s <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h

/-- A site of a kind that fires matrix events is of the class of the matrix events. -/
theorem cls_of_matrixKind {s : Site} (h : s.kind ∈ matrixKinds) : siteCls s = .matrix := by
  rw [siteCls_kind]
  simp only [matrixKinds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> rw [h] <;> rfl

/-- A site of the kind of an election or a shuffle is of the class of the warp collectives. -/
theorem cls_of_collKind {s : Site} (h : s.kind ∈ [SiteKind.elect, SiteKind.shfl]) :
    siteCls s = .coll := by
  rw [siteCls_kind]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> rw [h] <;> rfl

/-- A site of the class of the polls is an `mbarrier.try_wait`. -/
theorem poll_site {s : Site} (h : siteCls s = .poll) : ∃ j, s = .mbarWait j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

/-- The ten polls of the program: the one of the startup at instruction 384, the others in the
three tile loops. -/
theorem wait_pc_cases : ∀ j : Fin 10, (Site.mbarWait j).pc = 384 ∨
    (1402 < (Site.mbarWait j).pc ∧ (Site.mbarWait j).pc < 3113) := by decide

/-- The collective positions are at instructions up to 312. -/
theorem collAll_le : ∀ p ∈ collAll, p ≤ 312 := by decide

/-- **No matrix instruction lies below an instruction up to 2105**, and such an instruction is
no row write of an `stmatrix`: the consumer's count `matBefore` is 0 there. -/
theorem matBefore_early {s : Site} (h : s.pc ≤ 2105) : matBefore s = 0 := by
  rw [matBefore_eq (by omega)]
  have h1 : (Top.matrixSites.filter (fun e => e.1 < s.pc)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun e he => ?_
    have := List.all_eq_true.mp matrixSites_all e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [decide_eq_true_eq]
    omega
  have h2 : s.kind ≠ .matrixStoreWr := by
    intro hk
    obtain ⟨j, row, rfl⟩ : ∃ j row, s = .matrixStoreWr j row := by
      cases s <;> first | exact ⟨_, _, rfl⟩ | cases hk
    have h3 := matrix_pc_range (s := .matrixStore j) rfl
    have h4 : (Site.matrixStoreWr j row).pc = (Site.matrixStore j).pc := rfl
    omega
  rw [h1, ite_eq_right h2]
  rfl

/-- The collectives below an instruction, in the terms of the startup phase's list. -/
theorem collOf_eq (w pc : Nat) :
    ((Startup.collList w).filter (· < pc)).length = collOf w pc := rfl

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) (hub : ∀ k, NoUb X g k)
include hpre hX hg hub

/-! ### The `bar.sync 0` count orders the phases -/

/-- **Field `bar0`** at a followed state up to the end of the trace. -/
theorem bar0_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = bar0Of d.site.pc :=
  (stage hpre hX hg hk hσ).bar0 (hub k)

/-- **Before a state at an instruction up to 1402 every followed state is at an instruction up
to 1402.** -/
theorem early_before {k i : Nat} {d di : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) (hpc : d.site.pc ≤ 1402) (hi : i ≤ k)
    (hσi : At (code L) X g i di) : di.site.pc ≤ 1402 := by
  by_contra h
  have h1 := bar0_at hpre hX hg hub hk hσ
  have h2 := bar0_at hpre hX hg hub (le_trans hi hk) hσi
  have h3 := count_mono (Execution.isBarId 0) (X.tr g) hi
  have h4 : bar0Of d.site.pc ≤ bar0Of 1402 := bar0Of_mono hpc
  have h5 : bar0Of 1403 ≤ bar0Of di.site.pc := bar0Of_mono (by omega)
  rw [bar0Of_1402] at h4
  rw [bar0Of_1403] at h5
  omega

/-- **A thread at an instruction up to 1402 has made no matrix event.** -/
theorem early_matrix {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hpc : d.site.pc ≤ 1402) : ((X.tr g).take k).countP isMatrix = 0 :=
  count_zero_of_state (sounds hpre) hX firedOnly_isMatrix hσ (Nat.le_succ k)
    fun i di hik hdi => .inl fun hmem => by
      have hp := early_before hpre hX hg hub hk hσ hpc (Nat.le_of_lt hik) hdi
      have := matrix_pc_range (cls_of_matrixKind hmem)
      omega

/-- **A thread at an instruction up to 1402 has made no named barrier** (`bar.sync 8`): the
barriers up to 1402 are `bar.sync 0`. -/
theorem early_bar8 {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hpc : d.site.pc ≤ 1402) : ((X.tr g).take k).countP (Execution.isBarId 8) = 0 :=
  count_zero_of_state (sounds hpre) hX (firedOnly_isBarId 8) hσ (Nat.le_succ k)
    fun i di hik hdi => .inr fun e he => by
      by_cases hb : di.site.kind = .bar
      · obtain ⟨j, hj⟩ := site_of_bar hb
        have hp := early_before hpre hX hg hub hk hσ hpc (Nat.le_of_lt hik) hdi
        have hm : di.site.pc ∈ bar0Pcs := by
          rcases bar_pc j with h | h
          · rw [hj]
            exact h
          · rw [hj] at hp
            omega
        rw [isBarId_bar0 (sounds hpre) hX he hdi hm 8]
        rfl
      · exact not_class_of_kind (sounds hpre) hX (firedOnly_isBarId 8) he hdi (by simpa using hb)

omit hub in
/-- **From the exit of the startup phase on, every followed state is at instruction 387 or
later.** -/
theorem late_pc {j0 i : Nat} {s0 di : D} (past : StartupDone P L X g j0 s0) (hji : j0 ≤ i)
    (hi : i ≤ (X.tr g).length) (hσi : At (code L) X g i di) : 387 ≤ di.site.pc := by
  have hst := stage hpre hX hg hi hσi
  by_contra hlt
  exact (hst.of_pc_startup (by omega)).inv.not_left ⟨j0, hji, s0, past.state, past.out.1⟩

omit hub in
/-- **Field `coll` past the startup phase**: the thread's shuffles and elections are all the
collective positions of its warp. -/
theorem coll_late {j0 k : Nat} {s0 d : D} (past : StartupDone P L X g j0 s0) (hj : j0 ≤ k)
    (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d) :
    ((X.tr g).take k).countP isWarpColl = collOf (g % L.block / 32) d.site.pc := by
  have h1 : ((X.tr g).take k).countP isWarpColl = ((X.tr g).take j0).countP isWarpColl :=
    count_transport_of_state (sounds hpre) hX Compute.firedOnly_isWarpColl hj hσ
      (Nat.le_succ k) fun i di h1 h2 hdi => .inl fun hmem => by
        have hp := late_pc hpre hX hg past h1 (by omega) hdi
        have := collAll_le _ (coll_pc (cls_of_collKind hmem)).1
        omega
  have h0 : s0.site.pc = 387 := by
    rw [past.out.1.1.site]
    rfl
  have hd := late_pc hpre hX hg past hj hk hσ
  have hstart : ((X.tr g).take j0).countP isWarpColl =
      ((Startup.collList (warp g)).filter (· < s0.site.pc)).length :=
    Startup.coll_startup (.inr past.out)
  rw [h1, hstart, collOf_eq, warp_eq hpre, h0,
    Compute.collOf_late (by omega), Compute.collOf_late (by omega)]

/-! ### The startup's exit behind a state of a later phase -/

omit hpre hX hg hub in
/-- **A followed state is in the startup phase, or the thread left the startup phase at or
before it** (with the history record of that exit). -/
theorem startup_or_done {k : Nat} {d : D} (hst : Stage P L X g k d) :
    Startup.InvE P X g k d ∨ ∃ j0 s0, StartupDone P L X g j0 s0 ∧ j0 ≤ k := by
  cases hst with
  | startup hI => exact .inl hI
  | conversion past hj hI => exact .inr ⟨_, _, past, hj⟩
  | carryLoad past hj hI =>
    obtain ⟨j1, s1, p1, hlen, -⟩ := past.entry
    exact .inr ⟨j1, s1, p1, by omega⟩
  | compute hr past hj hin hI =>
    obtain ⟨j2, s2, p2, hlen2, -⟩ := past.entry
    obtain ⟨j1, s1, p1, hlen, -⟩ := p2.entry
    exact .inr ⟨j1, s1, p1, by omega⟩
  | producer hr past hj hen hI =>
    obtain ⟨j2, s2, p2, hlen2, -⟩ := past.entry
    obtain ⟨j1, s1, p1, hlen, -⟩ := p2.entry
    exact .inr ⟨j1, s1, p1, by omega⟩
  | store hr past hj hin hI hW =>
    obtain ⟨j2, s2, p2, hlen2, -⟩ := past.entry
    obtain ⟨j1, s1, p1, hlen, -⟩ := p2.entry
    exact .inr ⟨j1, s1, p1, by omega⟩
  | epilogue past hj hW hI =>
    obtain ⟨j3, s3, p3, hj3, -⟩ := past.entry
    obtain ⟨j2, s2, p2, hlen2, -⟩ := p3.entry
    obtain ⟨j1, s1, p1, hlen, -⟩ := p2.entry
    exact .inr ⟨j1, s1, p1, by omega⟩

/-! ### The fields about the tile index and the ledgers -/

omit hub in
/-- **Field `coll`**: the shuffles and elections of a thread are the collective positions of
its warp below the state's instruction. -/
theorem coll_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d) :
    ((X.tr g).take k).countP isWarpColl = collOf (g % L.block / 32) d.site.pc := by
  rcases startup_or_done (stage hpre hX hg hk hσ) with hI | ⟨j0, s0, past, hj⟩
  · rw [Startup.coll_startup (.inl hI), collOf_eq, warp_eq hpre]
  · exact coll_late hpre hX hg past hj hk hσ

omit hub in
/-- **Field `collAt`**: a state at a shuffle or an election is at a collective position of the
thread's own warp. -/
theorem collAt_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hc : siteCls d.site = .coll) : d.site.pc ∈ collPcs (g % L.block / 32) := by
  have hp := collAll_le _ (coll_pc hc).1
  have hI := (stage hpre hX hg hk hσ).of_pc_startup (by omega)
  rw [warp_eq hpre]
  exact Startup.collAt_startup hI.inv (coll_site hc)

/-! ### From the instruction and the role to the phase's invariant -/

omit hpre hX hg hub in
/-- A followed state of a compute thread between the instructions 1402 and 3113 is a state of
the Compute phase. -/
theorem compute_inv {k : Nat} {d : D} (hst : Stage P L X g k d) (h1 : 1402 < d.site.pc)
    (h2 : d.site.pc < 3113) (hr : tid g < 128) :
    ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧ Compute.In P L X g j0 s0 ∧
      Compute.Inv P L X g j0 k d := by
  have hrange : 2105 < d.site.pc ∧ d.site.pc ≤ 2944 := by
    rcases hst.pc_cases with h | h | h | ⟨-, h⟩ | ⟨hr', h⟩ | ⟨hr', h⟩ | h
    · omega
    · omega
    · omega
    · omega
    · have := (warp_eq4_iff g).mp hr'
      omega
    · have := (warp_eq5_iff g).mp hr'
      omega
    · omega
  exact (hst.of_pc_compute hrange.1 hrange.2).2

omit hpre hX hg hub in
/-- A followed state of a thread of the load warp between the instructions 1402 and 3113 is a
state of the Producer phase. -/
theorem producer_inv {k : Nat} {d : D} (hst : Stage P L X g k d) (h1 : 1402 < d.site.pc)
    (h2 : d.site.pc < 3113) (hr : warp g = 4) :
    ∃ j0 s0, CarryLoadDone P L X g j0 s0 ∧ j0 ≤ k ∧ Producer.Entered P L X g j0 ∧
      Producer.Inv P L X g k d := by
  have h4 := (warp_eq4_iff g).mp hr
  have hrange : d.site.pc ≤ 2105 := by
    rcases hst.pc_cases with h | h | h | ⟨hr', h⟩ | ⟨-, h⟩ | ⟨hr', h⟩ | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := (warp_eq5_iff g).mp hr'
      omega
    · omega
  exact (hst.of_pc_producer h1 hrange).2

omit hpre hX hg hub in
/-- A followed state of a thread of the store warp between the instructions 1402 and 3113,
with no undefined-behaviour event before it, is a state of the Store phase. -/
theorem store_inv {k : Nat} {d : D} (hst : Stage P L X g k d) (h1 : 1402 < d.site.pc)
    (h2 : d.site.pc < 3113) (hr : warp g = 5) (hu : NoUb X g k) : Store.Inv P X g k d := by
  have h5 := (warp_eq5_iff g).mp hr
  have hrange : 2944 < d.site.pc ∧ d.site.pc ≤ 3112 := by
    rcases hst.pc_cases with h | h | h | ⟨hr', h⟩ | ⟨hr', h⟩ | ⟨-, h⟩ | h
    · omega
    · omega
    · omega
    · omega
    · have := (warp_eq4_iff g).mp hr'
      omega
    · omega
    · omega
  obtain ⟨-, _, _, -, -, -, hI, -⟩ := hst.of_pc_store hrange.1 hrange.2
  exact hI hu

omit hpre hX hg hub in
/-- A followed state from instruction 3113 on, with no undefined-behaviour event before it, is
a state of the epilogue: the history record of the thread's tile loop, and the invariant. -/
theorem epi_inv {k : Nat} {d : D} (hst : Stage P L X g k d) (h : 3113 ≤ d.site.pc)
    (hu : NoUb X g k) :
    ∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 ≤ k ∧ Epilogue.InvW P X g j0 k d ∧
      Epilogue.Inv P L X g j0 k d := by
  obtain ⟨j0, s0, past, hj, hW, hI⟩ := hst.of_pc_epilogue h (.inl hu)
  exact ⟨j0, s0, past, hj, hW, hI hu⟩

omit hpre hX hg hub in
/-- The exit of the Compute phase behind the epilogue of a compute thread. -/
theorem compute_out {j : Nat} {s : D} (past : TileDone P L X g j s) (hr : tid g < 128) :
    ∃ j0, Compute.Out P L X g j0 j s := by
  obtain ⟨j0, s0, -, -, h⟩ := past.entry
  rcases h with ⟨-, -, ho, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · exact ⟨j0, ho⟩
  · have := (warp_eq4_iff g).mp hw
    omega
  · have := (warp_eq5_iff g).mp hw
    omega

omit hpre hX hg hub in
/-- The exit of the Producer phase behind the epilogue of a thread of the load warp. -/
theorem producer_out {j : Nat} {s : D} (past : TileDone P L X g j s) (hr : warp g = 4) :
    Producer.Out P L X g j s := by
  have h4 := (warp_eq4_iff g).mp hr
  obtain ⟨j0, s0, -, -, h⟩ := past.entry
  rcases h with ⟨hc, -⟩ | ⟨-, -, ho, -⟩ | ⟨hw, -⟩
  · omega
  · exact ho
  · have := (warp_eq5_iff g).mp hw
    omega

omit hpre hX hg hub in
/-- The exit of the Store phase behind the epilogue of a thread of the store warp. -/
theorem store_out {j : Nat} {s : D} (past : TileDone P L X g j s) (hr : warp g = 5) :
    Store.Out P X g j s := by
  have h5 := (warp_eq5_iff g).mp hr
  obtain ⟨j0, s0, -, -, h⟩ := past.entry
  rcases h with ⟨hc, -⟩ | ⟨hw, -⟩ | ⟨-, -, ho, -⟩
  · omega
  · have := (warp_eq4_iff g).mp hw
    omega
  · exact ho

omit hpre hX hg hub in
/-- **A class of events that no event of the epilogue belongs to keeps its count from the
entry of the epilogue.** -/
theorem epi_count {j0 k : Nat} {d : D} (hI : Epilogue.Inv P L X g j0 k d) {c : Event → Bool}
    (hc : Epilogue.Quiet P L g c) :
    ((X.tr g).take k).countP c = ((X.tr g).take j0).countP c := by
  obtain ⟨pos, -, -, -, -, -, hq⟩ := hI
  exact hq c hc

omit hpre hX hg hub in
theorem bar8Of_low {pc T : Nat} (h : pc ≤ 2913) : bar8Of pc T = T := by
  unfold bar8Of
  rw [ite_eq_right (by omega)]

omit hpre hX hg hub in
theorem bar8Of_high {pc T : Nat} (h : 2944 < pc) : bar8Of pc T = T := by
  unfold bar8Of
  rw [ite_eq_right (by omega)]

omit hpre hX hg hub in
theorem matBefore_late {s : Site} (h : 3113 ≤ s.pc) : matBefore s = 0 := by
  unfold matBefore
  rw [ite_eq_left h]

/-! ### The tile index -/

/-- **Field `tile_le`**: the tile index is at most the tile count. -/
theorem tile_le_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) : tileNum P L g d ≤ ctaTiles P (g / L.block) := by
  have hst := stage hpre hX hg hk hσ
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · rw [tiles_eq hpre]
      rcases role_cases g with hr | hr | hr
      · rw [tileNum_compute h1 h2 hr]
        exact Compute.tileOf_le P g d
      · obtain ⟨j0, s0, -, -, -, hI⟩ := producer_inv hst h1 h2 hr
        rw [tileNum_producer h1 h2 hr]
        exact (Producer.tile_producer hpre hI).1
      · rw [tileNum_store h1 h2 hr]
        exact (Store.tileIdx_store hpre (L := L) (store_inv hst h1 h2 hr (hub k))).1
    · rw [tileNum_end h2]
  · rw [tileNum_start h1]
    exact Nat.zero_le _

omit hub in
/-- **Field `tile_matrix`**: a thread at a matrix event is a compute thread inside a tile. -/
theorem tile_matrix_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hm : siteCls d.site = .matrix) :
    g % L.block < 128 ∧ tileNum P L g d < ctaTiles P (g / L.block) := by
  have hst := stage hpre hX hg hk hσ
  have hp := matrix_pc_range hm
  obtain ⟨hr, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute (by omega) (by omega)
  rw [tileNum_compute (by omega) (by omega) hr, tiles_eq hpre]
  exact Compute.tile_matrix_compute hpre hI hm

/-! ### The ledgers of a compute thread -/

/-- **Field `bar8`**: the named barriers of a compute thread. -/
theorem bar8_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hr : tid g < 128) :
    ((X.tr g).take k).countP (Execution.isBarId 8) = bar8Of d.site.pc (tileNum P L g d) := by
  have hst := stage hpre hX hg hk hσ
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr]
      exact Compute.bar8_compute hpre hI
    · obtain ⟨j0, s0, past, -, -, hI⟩ := epi_inv hst h2 (hub k)
      obtain ⟨j1, ho⟩ := compute_out past hr
      rw [epi_count hI (Epilogue.quiet_isBarId (by decide)), Compute.bar8_out ho,
        Compute.tileOf_exit ho.1, ho.1.site, Compute.exit_pc, tileNum_end h2, tiles_eq hpre,
        bar8Of_high (by omega), bar8Of_high (by omega)]
  · rw [early_bar8 hpre hX hg hub hk hσ h1, tileNum_start h1, bar8Of_low (by omega)]

/-- **Field `matrix`**: the matrix events of a compute thread. -/
theorem matrix_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hr : tid g < 128) :
    ((X.tr g).take k).countP isMatrix = 182 * tileNum P L g d + matBefore d.site := by
  have hst := stage hpre hX hg hk hσ
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr]
      exact Compute.matrix_compute hpre hI
    · obtain ⟨j0, s0, past, -, -, hI⟩ := epi_inv hst h2 (hub k)
      obtain ⟨j1, ho⟩ := compute_out past hr
      rw [epi_count hI Epilogue.quiet_isMatrix, Compute.matrix_out ho,
        Compute.tileOf_exit ho.1, ho.1.site, Compute.matBefore_exit, tileNum_end h2,
        tiles_eq hpre, matBefore_late h2]
  · rw [early_matrix hpre hX hg hub hk hσ h1, tileNum_start h1, matBefore_early (by omega)]

/-- **Field `arrLoadEmpty`**: a compute thread has arrived on the "empty" mbarrier of an input
stage once per earlier tile of that stage. -/
theorem arrLoadEmpty_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) (hr : tid g < 128) (st : Fin 3) :
    uses 3 (tileNum P L g d) st.val ≤
      arrivals ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take k) := by
  have hst := stage hpre hX hg hk hσ
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr]
      exact Compute.arrLoadEmpty_compute hpre hI st
    · obtain ⟨j0, s0, past, hj, -, -⟩ := epi_inv hst h2 (hub k)
      obtain ⟨j1, ho⟩ := compute_out past hr
      have h := (Compute.arr_out ho).1 st
      rw [Compute.tileOf_exit ho.1] at h
      rw [tileNum_end h2, tiles_eq hpre]
      exact le_trans h (count_mono _ _ hj)
  · rw [tileNum_start h1, Protocol.uses_zero 3 st.val st.isLt]
    exact Nat.zero_le _

/-- **Field `arrStoreFull`**: a compute thread has arrived on the "full" mbarrier of an output
stage once per earlier tile of that stage. -/
theorem arrStoreFull_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) (hr : tid g < 128) (o : Fin 2) :
    uses 2 (tileNum P L g d) o.val ≤
      arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) := by
  have hst := stage hpre hX hg hk hσ
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr]
      exact Compute.arrStoreFull_compute hpre hI o
    · obtain ⟨j0, s0, past, hj, -, -⟩ := epi_inv hst h2 (hub k)
      obtain ⟨j1, ho⟩ := compute_out past hr
      have h := (Compute.arr_out ho).2 o
      rw [Compute.tileOf_exit ho.1] at h
      rw [tileNum_end h2, tiles_eq hpre]
      exact le_trans h (count_mono _ _ hj)
  · rw [tileNum_start h1, Protocol.uses_zero 2 o.val o.isLt]
    exact Nat.zero_le _

/-! ### The ledgers of the two leaders -/

omit hX hg hub in
/-- The load leader of a block has index 128 in its block: it is of the load warp. -/
theorem loadLeader_tid (hgl : g = loadLeader L (g / L.block)) : tid g = 128 := by
  have hb := hpre.block
  unfold tid
  rw [hgl]
  simp only [loadLeader, Protocol.thr, hb]
  omega

omit hX hg hub in
/-- The store leader of a block has index 160 in its block: it is of the store warp. -/
theorem storeLeader_tid (hgl : g = storeLeader L (g / L.block)) : tid g = 160 := by
  have hb := hpre.block
  unfold tid
  rw [hgl]
  simp only [storeLeader, Protocol.thr, hb]
  omega

/-- **Field `arrLoadFull`**: the load leader has made its arrival and issued its 70 loads for
every earlier tile of a load stage. -/
theorem arrLoadFull_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) (hgl : g = loadLeader L (g / L.block)) (st : Fin 3) :
    uses 3 (tileNum P L g d) st.val ≤
        arrivals ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k) ∧
      70 * uses 3 (tileNum P L g d) st.val ≤
        ((X.tr g).take k).countP (issuesTo ((Bar.loadFull st).loc L (g / L.block))) := by
  have hst := stage hpre hX hg hk hσ
  have ht := loadLeader_tid hpre hgl
  have hr : warp g = 4 := (warp_eq4_iff g).mpr (by omega)
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · obtain ⟨j0, s0, -, -, -, hI⟩ := producer_inv hst h1 h2 hr
      rw [tileNum_producer h1 h2 hr]
      exact (Producer.tile_producer hpre hI).2.2 st
    · obtain ⟨j0, s0, past, hj, -, -⟩ := epi_inv hst h2 (hub k)
      have ho := producer_out past hr
      obtain ⟨-, ha, hi⟩ := Producer.exit_counts ht ho.2 st
      rw [tileNum_end h2, tiles_eq hpre]
      exact ⟨le_trans (le_of_eq ha.symm) (count_mono _ _ hj),
        le_trans (le_of_eq hi.symm) (count_mono _ _ hj)⟩
  · rw [tileNum_start h1, Protocol.uses_zero 3 st.val st.isLt]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

omit hX hg hub in
/-- At the exit of the Store phase a thread of the store warp has arrived on the "empty"
mbarrier of an output stage once per tile of that stage (the leader of a nonempty sequence), or
its sequence has no tile or it is no leader and the bound is about the leader only. -/
theorem store_arr_out {k : Nat} {s : D} (ho : Store.Out P X g k s) (hl0 : lane g = 0)
    (o : Fin 2) :
    uses 2 (tiles (P.length (seqOf P g))) o.val ≤
      arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) := by
  have hl := ho.2
  have ho2 := o.isLt
  rw [← Store.emptyBar_eq hpre g o]
  by_cases hlen : 1 ≤ P.length (seqOf P g)
  · simp only [Store.ledExit, hl0, hlen, and_self, ↓reduceIte] at hl
    have h0 : arrivals (Store.emptyBar P g 0) ((X.tr g).take k) =
        (tiles (P.length (seqOf P g)) + 1) / 2 := congrArg Store.Led.arrE0 hl
    have h1 : arrivals (Store.emptyBar P g 1) ((X.tr g).take k) =
        tiles (P.length (seqOf P g)) / 2 := congrArg Store.Led.arrE1 hl
    obtain ⟨v, hv⟩ := o
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    · simp only [uses, h0]
      omega
    · simp only [uses, h1]
      omega
  · have h0 : P.length (seqOf P g) = 0 := by omega
    rw [h0]
    simp only [uses, tiles]
    omega

/-- **Field `arrStoreEmpty`**: the store leader has arrived on the "empty" mbarrier of an output
stage once per earlier tile of that stage. -/
theorem arrStoreEmpty_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k d) (hgl : g = storeLeader L (g / L.block)) (o : Fin 2) :
    uses 2 (tileNum P L g d) o.val ≤
      arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) := by
  have hst := stage hpre hX hg hk hσ
  have ht := storeLeader_tid hpre hgl
  have hr : warp g = 5 := (warp_eq5_iff g).mpr (by omega)
  have hl0 : lane g = 0 := by
    have := tid_eq g
    have := lane_lt g
    omega
  rcases Nat.lt_or_ge 1402 d.site.pc with h1 | h1
  · rcases Nat.lt_or_ge d.site.pc 3113 with h2 | h2
    · rw [tileNum_store h1 h2 hr]
      exact (Store.tileIdx_store hpre (store_inv hst h1 h2 hr (hub k))).2.2 o
    · obtain ⟨j0, s0, past, hj, -, -⟩ := epi_inv hst h2 (hub k)
      rw [tileNum_end h2, tiles_eq hpre]
      exact le_trans (store_arr_out hpre (store_out past hr) hl0 o) (count_mono _ _ hj)
  · rw [tileNum_start h1, Protocol.uses_zero 2 o.val o.isLt]
    exact Nat.zero_le _

omit hub in
/-- **Field `arrState`**: the load leader past its third `bar.sync 0` has arrived on the state
barrier and issued the 16 loads of the initial state. -/
theorem arrState_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hgl : g = loadLeader L (g / L.block)) (hpc : 379 < d.site.pc) :
    1 ≤ arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k) ∧
      16 ≤ ((X.tr g).take k).countP (issuesTo (Bar.state.loc L (g / L.block))) := by
  rcases startup_or_done (stage hpre hX hg hk hσ) with hI | ⟨j0, s0, past, hj⟩
  · exact Startup.arrState_startup hpre hX hg hσ (.inl hI.inv) hgl hpc
  · have h0 := Startup.arrState_startup hpre hX hg past.state (.inr past.out.1) hgl
      (by rw [past.out.1.1.site]; decide)
    exact ⟨le_trans h0.1 (count_mono _ _ hj), le_trans h0.2 (count_mono _ _ hj)⟩

/-! ### Polls -/

/-- **Field `poll`**: a poll state polls one mbarrier of the thread's block, of which the
thread is a poller; it has made at most one successful poll of it per earlier tile of the
mbarrier's stage; in the startup the mbarrier is the state barrier; and every wait event the
state fires is on that mbarrier, with the parity of the thread's successful polls of it plus the
mbarrier's offset. -/
theorem poll_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hp : siteCls d.site = .poll) :
    ∃ b : Bar, pollerOf L (g / L.block) b g ∧
      okPolls (b.loc L (g / L.block)) ((X.tr g).take k) ≤ roundOf b (tileNum P L g d) ∧
      (d.site.pc ≤ 1402 → b = .state) ∧
      ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
        (code L g).AtD d t → kernel.code[d.site.pc]? = some ins →
        Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = b.loc L (g / L.block) ∧
            q % 2 = (okPolls l ((X.tr g).take k) + b.delta) % 2 := by
  have hst := stage hpre hX hg hk hσ
  obtain ⟨j, hj⟩ := poll_site hp
  have hpcs := wait_pc_cases j
  rw [← hj] at hpcs
  rcases hpcs with h384 | ⟨h1, h2⟩
  · have hI := hst.of_pc_startup (by omega)
    obtain ⟨h0, hfire⟩ := Startup.poll_startup hpre hg hI.inv hj
    refine ⟨.state, trivial, ?_, fun _ => rfl, ?_⟩
    · rw [h0]
      exact Nat.zero_le _
    · intro t ins e o hat hc hf l q ok acq sc hkind
      obtain ⟨rfl, rfl⟩ := hfire hat hc hf l q ok acq sc hkind
      refine ⟨rfl, ?_⟩
      rw [h0]
      rfl
  · rcases role_cases g with hr | hr | hr
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr]
      exact Compute.poll_compute hpre hI hp
    · obtain ⟨j0, s0, -, -, -, hI⟩ := producer_inv hst h1 h2 hr
      obtain ⟨st, hlead, hcnt, hpc, hfire⟩ := Producer.poll_producer hpre hg hr hI ⟨j, hj⟩
      rw [tileNum_producer h1 h2 hr]
      refine ⟨.loadEmpty st, hlead, le_of_eq hcnt, fun h => absurd h (by omega), ?_⟩
      intro t ins e o hat hc hf l q ok acq sc hkind
      exact hfire hat hc hf l q ok acq sc hkind
    · have hI := store_inv hst h1 h2 hr (hub k)
      obtain ⟨t, -, ht, hlt, hlead, hpc, hcnt, hfire⟩ := Store.poll_store hpre hg hI hj
      rw [tileNum_store h1 h2 hr, ht]
      refine ⟨.storeFull (Protocol.stageOf t), hlead, le_of_eq hcnt,
        fun h => absurd h (by omega), ?_⟩
      intro tt ins e o hat hc hf l q ok acq sc hkind
      obtain ⟨hl, hq⟩ := hfire hat hc hf l q ok acq sc hkind
      exact ⟨hl, hq⟩

/-- **Field `pollStage`**: a wait event that a poll state fires on the "full" mbarrier of a
load stage or of a store stage is on the stage of the state's tile, and the tile index is below
the tile count. -/
theorem pollStage_at {k : Nat} {d : D} (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k d)
    (hp : siteCls d.site = .poll) {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (q : Nat)
    (ok acq : Bool) (sc : MbarScope) :
    (∀ s : Fin 3, e.kind = .wait ((Bar.loadFull s).loc L (g / L.block)) q ok acq sc →
        s.val = tileNum P L g d % 3 ∧ tileNum P L g d < ctaTiles P (g / L.block)) ∧
      (∀ s : Fin 2, e.kind = .wait ((Bar.storeFull s).loc L (g / L.block)) q ok acq sc →
        s.val = tileNum P L g d % 2 ∧ tileNum P L g d < ctaTiles P (g / L.block)) := by
  have hst := stage hpre hX hg hk hσ
  obtain ⟨j, hj⟩ := poll_site hp
  have hpcs := wait_pc_cases j
  rw [← hj] at hpcs
  rcases hpcs with h384 | ⟨h1, h2⟩
  · have hI := hst.of_pc_startup (by omega)
    obtain ⟨h0, hfire⟩ := Startup.poll_startup hpre hg hI.inv hj
    refine ⟨fun s hk' => ?_, fun s hk' => ?_⟩
    · have h := (hfire hat hc hf _ q ok acq sc hk').1
      cases (Bar.loc_inj h).1
    · have h := (hfire hat hc hf _ q ok acq sc hk').1
      cases (Bar.loc_inj h).1
  · rcases role_cases g with hr | hr | hr
    · obtain ⟨j0, s0, -, -, -, hI⟩ := compute_inv hst h1 h2 hr
      rw [tileNum_compute h1 h2 hr, tiles_eq hpre]
      exact Compute.pollStage_compute hpre hI hp hat hc hf q ok acq sc
    · obtain ⟨j0, s0, -, -, -, hI⟩ := producer_inv hst h1 h2 hr
      refine ⟨fun s hk' => ?_, fun s hk' => ?_⟩
      · exact absurd rfl
          ((Producer.pollStage_producer hpre hg hr hI ⟨j, hj⟩ hat hc hf hk').1 s)
      · exact absurd rfl
          ((Producer.pollStage_producer hpre hg hr hI ⟨j, hj⟩ hat hc hf hk').2 s)
    · have hI := store_inv hst h1 h2 hr (hub k)
      obtain ⟨tl, -, ht, hlt, hlead, hpc, hcnt, hfire⟩ := Store.poll_store hpre hg hI hj
      refine ⟨fun s hk' => ?_, fun s hk' => ?_⟩
      · have h := (hfire hat hc hf _ q ok acq sc hk').1
        cases (Bar.loc_inj h).1
      · have h := (hfire hat hc hf _ q ok acq sc hk').1
        obtain rfl : s = Protocol.stageOf tl := Bar.storeFull.inj (Bar.loc_inj h).1
        rw [tileNum_store h1 h2 hr, ht, tiles_eq hpre]
        exact ⟨rfl, hlt⟩

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress

end
end

section

public section

/-!
# The progress contract along one step: barriers and the counted events left

The fields of `Proof/Schedule/Defs.lean: RefProgress` that speak about one step of a
thread's machine, from the followed state `d` before the thread's `k`-th event `e` to the
followed state `d'` after it, for the numbers `nums P L` of `ProgressNums.lean`.

* `barStep_at`, field `barStep`: a barrier event is fired at sub-step 0 and leads to a later
  instruction, at a tile index that is not smaller. For the nine `bar.sync 0` no phase is
  named: the event is the arrival at barrier 0 (`Ref.bar0_event`), so the thread's count of
  `bar.sync 0` grows by one, and that count is `bar0Of` of the state's instruction on both
  sides (`bar0_at`); the tile index is 0 before a barrier up to 1402 and the tile count after
  one from 3113 on. The named barrier at instruction 2913 is the Compute phase's
  (`Compute.barStep_compute`).
* `left_dec_at`, field `left_dec`: every step lowers the counted events left (`leftNum`) by
  the event's count (1, or 0 for a failed poll). Inside a phase this is the phase's own
  statement about its events left; across the border of two phases it is the choice of the
  bases in `leftNum` (the table in `ProgressNums.lean`): the successor is the exit state of the
  phase, whose instruction belongs to the next phase, and the next phase's events left at its
  entry state are bounded (`conv_left_le`, `CarryLoad.leftOf_le`, `loopLeft_entry`; 723 at the
  first instruction of the epilogue).
* `epi_pc_nxt`: in the epilogue the next position of every role is at a later instruction, so
  the distance of the instruction from the end of the program is a bound on the events left.

Everything is in the sub-namespace `Assembly.Progress`; `hub` is as in `ProgressState.lean`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress
open PTX PTX.Proof PTX.PCC PTX.V5.Progress
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses bar0Pcs ctaTiles)
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls bar0Of)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The events of the Conversion phase left at a state are at most 175 (the phase has
`3 + 4 * 43` events for a compute thread and `3 + 4 * 42` for the others). -/
theorem conv_left_le (g : Nat) (d : D) : Conversion.leftOf g d ≤ 175 := by
  unfold Conversion.leftOf Conversion.len Conversion.pairs Conversion.head
  split_ifs <;> omega

/-- **In the epilogue the next position is at a later instruction**, for every role. -/
theorem epi_pc_nxt (g : Nat) (pos : Epilogue.Pos) (hne : pos ≠ .exit) :
    pos.site.pc < (Epilogue.nxt g pos).site.pc := by
  cases pos with
  | exit => exact absurd rfl hne
  | st j =>
    have hj := j.isLt
    by_cases h1 : j.val + 1 < 128
    · rw [Epilogue.nxt, dite_eq_left h1, Epilogue.st_pc, Epilogue.st_pc]
      simp only
      omega
    · rw [Epilogue.nxt, dite_eq_right h1, Epilogue.st_pc]
      show _ < 3774
      omega
  | ts i =>
    have hi := i.isLt
    by_cases h1 : i.val + 1 < 16
    · rw [Epilogue.nxt, dite_eq_left h1, Epilogue.ts_pc, Epilogue.ts_pc]
      simp only
      omega
    · rw [Epilogue.nxt, dite_eq_right h1, Epilogue.ts_pc]
      show _ < 3832
      omega
  | bar7 => simp only [Epilogue.nxt]; split <;> decide
  | bar8 => simp only [Epilogue.nxt]; split <;> decide
  | _ => simp only [Epilogue.nxt]; decide

/-- The instruction of a state at a position of the Store phase: 1402 at the entry, otherwise
one of the store leader's loop. -/
theorem store_refAt_pc {pos : Store.Pos} {d : D} (hr : Store.RefAt P g pos d) :
    d.site.pc = 1402 ∨ (2944 < d.site.pc ∧ d.site.pc ≤ 3112) := by
  rw [hr.site]
  rcases Store.site_pc pos with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) (hub : ∀ k, NoUb X g k)
include hpre hX hg hub

/-- **Field `barStep`**: a barrier event is made at sub-step 0 and leads to a later
instruction, at a tile index that is not smaller. -/
theorem barStep_at {k pc id : Nat} {cnt : Option Nat} {m : BarMode} {d d' : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt m⟩) (hσ : At (code L) X g k d)
    (hσ' : At (code L) X g (k + 1) d') :
    d.site.sub = 0 ∧ d.site.pc < d'.site.pc ∧ tileNum P L g d ≤ tileNum P L g d' := by
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hsub, hpcs⟩ := bar_site_pc (sounds hpre) hX he hσ rfl
  have hst := stage hpre hX hg (Nat.le_of_lt hklt) hσ
  rcases hpcs with hb0 | h2913
  · have hev := bar0_event (sounds hpre) hX he hσ hb0
    have h1 := bar0_at hpre hX hg hub (Nat.le_of_lt hklt) hσ
    have h2 := bar0_at hpre hX hg hub (show k + 1 ≤ (X.tr g).length by omega) hσ'
    have h3 := count_snoc (Execution.isBarId 0) he
    have h4 : Execution.isBarId 0 (⟨pc, .bar id cnt m⟩ : Event) = true := by
      rw [hev]
      rfl
    rw [h4] at h3
    simp only [↓reduceIte] at h3
    have hlt : d.site.pc < d'.site.pc := Startup.bar0_lt (by
      unfold bar0Of at h1 h2
      omega)
    refine ⟨hsub, hlt, ?_⟩
    rcases Nat.lt_or_ge 1402 d.site.pc with h1402 | h1402
    · have h3113 : 3113 ≤ d.site.pc := by
        simp only [bar0Pcs, List.mem_cons, List.not_mem_nil, or_false] at hb0
        omega
      rw [tileNum_end h3113, tileNum_end (by omega)]
    · rw [tileNum_start h1402]
      exact Nat.zero_le _
  · obtain ⟨hr, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute (by omega) (by omega)
    obtain ⟨-, hlt, hle, hcase⟩ := Compute.barStep_compute hpre hX hg he hσ hI hσ'
    refine ⟨hsub, hlt, ?_⟩
    rw [tileNum_compute (d := d) (by omega) (by omega) hr]
    rcases hcase with hI' | hO
    · have hp' := Compute.site_compute hI'
      rw [tileNum_compute (d := d') (by omega) (by omega) hr]
      exact hle
    · have hpc' : d'.site.pc = 3113 := by
        rw [hO.1.site]
        rfl
      rw [tileNum_end (d := d') (by omega), tiles_eq hpre]
      exact Compute.tileOf_le P g d

/-- **Field `left_dec`**: every step of a followed thread lowers the counted events left by the
event's count. -/
theorem left_dec_at {k : Nat} {d d' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k d) (hn : Thread.next L g d e = some (some d')) :
    leftNum P g d' + (if e.counts then 1 else 0) ≤ leftNum P g d := by
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hσ' : At (code L) X g (k + 1) d' := by
    rw [At, Frame.stateAt_succ he, hσ]
    exact hn
  obtain ⟨c, hc, hc1⟩ : ∃ c, (if e.counts = true then 1 else 0) = c ∧ c ≤ 1 :=
    ⟨_, rfl, by split <;> omega⟩
  rw [hc]
  have hst := stage hpre hX hg (Nat.le_of_lt hklt) hσ
  cases hst with
  | startup hI =>
    have h1 := Startup.left_dec_startup hpre hX hg he hσ hI.inv hn
    rw [hc] at h1
    obtain ⟨s2, hσ2, hnext⟩ := Startup.inv_next hpre hX hg he hσ hI
    obtain rfl : s2 = d' := Option.some.inj (Option.some.inj (hσ2.symm.trans hσ'))
    have hp := pc_startup hI.inv
    rw [leftNum_startup (d := d) (by omega)]
    rcases hnext with h | h
    · have hp' := pc_startup h.inv
      rw [leftNum_startup (d := s2) (by omega)]
      omega
    · have hs : s2.site.pc = 387 := by
        rw [h.1.1.site]
        rfl
      have hE := Startup.leftOf_exit h.1.1
      have hlen := conv_left_le g s2
      rw [leftNum_conversion (d := s2) (by omega) (by omega)]
      omega
  | conversion past hj hI =>
    have hp := pc_conversion hI
    rw [leftNum_conversion (d := d) (by omega) (by omega)]
    rcases Conversion.left_dec_conversion hpre hX hg he hσ hI hn with ⟨hI', h⟩ | ⟨-, hout, h⟩
    · have hp' := pc_conversion hI'
      rw [leftNum_conversion (d := d') (by omega) (by omega)]
      omega
    · have hs' : 622 ≤ d'.site.pc ∧ d'.site.pc < 1402 := by
        rw [hout.1.site]
        split_ifs <;> decide
      have hle := CarryLoad.leftOf_le d'
      rw [leftNum_carry (d := d') hs'.1 hs'.2]
      omega
  | carryLoad past hj hI =>
    have h := CarryLoad.leftOf_dec hpre hX hg he hσ hI hn
    have hp := pc_carryLoad hI
    rw [leftNum_carry (d := d) (by omega) (by omega)]
    rcases CarryLoad.inv_next hpre hX hg he hσ hI hn with hI' | ⟨-, hO⟩
    · have hp' := pc_carryLoad hI'
      rw [leftNum_carry (d := d') (by omega) (by omega)]
      omega
    · have hs' := hO.1.site
      have hpc' : d'.site.pc = 1402 := by
        rw [hs']
        rfl
      have hle := loopLeft_entry (P := P) (g := g) hs'
      have h1 : CarryLoad.leftOf d' = 1 := by
        simp only [CarryLoad.leftOf, hpc']
      rw [leftNum_loop (d := d') (by omega) (by omega)]
      omega
  | compute hr past hj hin hI =>
    have hp := pc_compute hI
    rw [leftNum_loop (d := d) (by omega) (by omega), loopLeft_compute hr]
    obtain ⟨hcase, h⟩ := Compute.leftOf_dec hpre hX hg he hσ hI hn
    rw [hc] at h
    rcases hcase with hI' | hO
    · have hp' := pc_compute hI'
      rw [leftNum_loop (d := d') (by omega) (by omega), loopLeft_compute hr]
      omega
    · have hpc' : d'.site.pc = 3113 := by
        rw [hO.1.site]
        rfl
      rw [leftNum_epilogue (d := d') (by omega), hpc']
      omega
  | producer hr past hj hen hI =>
    have hp := pc_producer hI
    rw [leftNum_loop (d := d) (by omega) (by omega), loopLeft_producer hr]
    rcases Producer.leftOf_dec hpre hX hg hr he hσ hI hn with ⟨hI', h⟩ | ⟨hO, h⟩
    · have hp' := pc_producer hI'
      rw [hc] at h
      rw [leftNum_loop (d := d') (by omega) (by omega), loopLeft_producer hr]
      omega
    · have hpc' : d'.site.pc = 3113 := by
        rw [hO.1.site]
        rfl
      rw [hc] at h
      rw [leftNum_epilogue (d := d') (by omega), hpc']
      omega
  | store hr past hj hin hI hW =>
    have hI := hI (hub k)
    have hp := pc_store_inv hI
    rw [leftNum_loop (d := d) (by omega) (by omega), loopLeft_store hr]
    rcases Store.leftOf_dec hpre hg he hσ hI hn with ⟨⟨pos', hr'⟩, h⟩ | ⟨hE, h⟩
    · have hp' := store_refAt_pc hr'
      rw [hc] at h
      rw [leftNum_loop (d := d') (by omega) (by omega), loopLeft_store hr]
      omega
    · have hpc' : d'.site.pc = 3113 := by
        rw [hE.site]
        rfl
      rw [leftNum_epilogue (d := d') (by omega), hpc']
      omega
  | epilogue past hj hW hI =>
    have hW' := Epilogue.epilogue_weak hpre hX hg past.state past.into
      (show _ ≤ k + 1 by omega) (show k + 1 ≤ (X.tr g).length by omega) hσ'
    have hp := pc_epilogue hW
    have hp' := pc_epilogue hW'
    obtain ⟨pos, hr, hon, hkp, -⟩ := hW
    obtain ⟨pos', hr', hon', hkp', -⟩ := hW'
    have hne : pos ≠ .exit := by
      rintro rfl
      obtain ⟨site, w, p, x⟩ := d
      obtain rfl : site = .exit 0 := hr.site
      rw [Thread.next_exit_0] at hn
      cases hn
    have hpos : pos' = Epilogue.nxt g pos :=
      Epilogue.ord_inj hon' (Epilogue.onPath_nxt hon) (by rw [Epilogue.ord_nxt hon hne]; omega)
    have hlt := epi_pc_nxt g pos hne
    rw [← hpos, ← hr.site, ← hr'.site] at hlt
    rw [leftNum_epilogue (d := d) hp.1, leftNum_epilogue (d := d') hp'.1]
    omega

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress

end

public section

/-!
# The progress contract at a thread's last state: whole-warp events and stopped machines

The fields of `Proof/Schedule/Defs.lean: RefProgress` that are the scheduling library's
facts about whole-warp events, word for word, and the field about a thread whose machine has
stopped. Most of them speak about the state after a thread's LAST event (position
`(X.tr g).length`), which `stage` covers.

* `collEvent_at`, `collTmpl_at`, `collKind_at`: fields `collShape` and `collKind`. A shuffle or
  an election is fired only at a shuffle or an election site, all of which are at instructions
  up to 312, so the state is in the startup phase (`Stage.of_pc_startup`) and the startup's
  statements apply (`Startup.collShape_startup`, `collTmpl_startup`, `collKind_startup`). The
  function of the field is `collF`: the instruction and the static part of the `n`-th
  collective of a warp (`Startup.collShapeAt`).
* `matrixShape_at`, `matrixPrev_at`: fields `matrixShape` and `matrixPrev`. A matrix site is at
  an instruction of the compute loop, so the state is in the Compute phase
  (`Stage.of_pc_compute`), whose statements apply.
* `dead_unblocking`, `deadReleased_at`: field `deadReleased`. A machine stops (its successor
  along an event is `none`) only at a data condition of the Conversion, the CarryLoad, the
  Compute or the Store phase (`dead_cases`, `Tracked.lean`). The event before the stop is no
  `bar.sync` and no bulk-group wait: after each of those the machine has a successor state
  (`next_bar_some`; `Conversion.st_bar_1` at instruction 621; `Store.store_good` at 3093), and
  the program fires no other blocking kind of event. So the thread's last event never blocks,
  and the thread is released (`V5.Progress.released_of_unblocking`).

Everything is in the sub-namespace `Assembly.Progress`; `hub` is as in `ProgressState.lean`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress
open PTX PTX.Proof PTX.PCC PTX.V5.Progress
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls coll_pc matrix_pc_range wkey)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The instruction and the static part of the `n`-th warp collective of a warp**, as the
function the field `collShape` asks for: the key of a warp is its block and its index in the
block, and the collectives depend on the index only. -/
@[expose]
def collF (c : Nat × Nat) (n : Nat) : Nat × CollShape := Startup.collShapeAt c.2 n

theorem collF_full (c : Nat × Nat) (n : Nat) : (collF c n).2.Full :=
  Startup.collShapeAt_full c.2 n

/-- The function of the field at a thread's warp key is the startup's at the thread's warp. -/
theorem collF_wkey (hpre : Pre P L mem0) (g n : Nat) :
    collF (wkey L g) n = Startup.collShapeAt (warp g) n := by
  simp only [collF, wkey, warp_eq hpre]

/-- **After a `bar.sync` other than those of the instructions 621 and 3113 the machine has a
successor state**, whatever the registers. -/
theorem next_bar_some (j : Fin 10) (h4 : j ≠ 4) (h7 : j ≠ 7) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (e : Event) :
    ∃ d', Thread.next L g ⟨.bar j, w, p, x⟩ e = some (some d') := by
  fin_cases j
  · exact ⟨_, Thread.next_bar_0 w p x e⟩
  · exact ⟨_, Thread.next_bar_1 w p x e⟩
  · exact ⟨_, Thread.next_bar_2 w p x e⟩
  · exact ⟨_, Thread.next_bar_3 w p x e⟩
  · exact absurd rfl h4
  · exact ⟨_, Thread.next_bar_5 w p x e⟩
  · exact ⟨_, Thread.next_bar_6 w p x e⟩
  · exact absurd rfl h7
  · exact ⟨_, Thread.next_bar_8 w p x e⟩
  · exact ⟨_, Thread.next_bar_9 w p x e⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-! ### Shuffles and elections -/

/-- **Field `collShape`, events**: a shuffle or an election of a thread has the static part of
the collective of its ordinal in the thread's warp. -/
theorem collEvent_at {k : Nat} {e : Event} {d : D} (hσ : At (code L) X g k d)
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (collF (wkey L g) (((X.tr g).take k).countP isWarpColl)).2 := by
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hkind := Compute.firedOnly_isWarpColl e _ hc (site_fires (sounds hpre) hX he hσ)
  have hp := collAll_le _ (coll_pc (cls_of_collKind hkind)).1
  have hI := (stage hpre hX hg (Nat.le_of_lt hklt) hσ).of_pc_startup (by omega)
  rw [collF_wkey hpre]
  exact Startup.collShape_startup hpre hX hg he hσ hI hc

/-- **Field `collShape`, templates**: at a thread's last state, when it is at a shuffle or an
election, the template of the instruction is undefined behaviour or the collective of the
thread's ordinal: its instruction and its static part. -/
theorem collTmpl_at {d : D} {t : TState} {m : Tmpl}
    (hσ : At (code L) X g (X.tr g).length d) (hc : siteCls d.site = .coll)
    (hat : (code L g).AtD d t) (hinv : (code L g).inv d)
    (hout : out kernel Assumptions.all L g t = .ev m) :
    (∃ f, m = .ub f) ∨
      (t.pc = (collF (wkey L g) ((X.tr g).countP isWarpColl)).1 ∧
        tmplShape m = some (collF (wkey L g) ((X.tr g).countP isWarpColl)).2) := by
  have hp := collAll_le _ (coll_pc hc).1
  have hI := (stage hpre hX hg le_rfl hσ).of_pc_startup (by omega)
  have h := Startup.collTmpl_startup hpre hg hI (coll_site hc) hat hinv hout
  rw [List.take_length] at h
  rw [collF_wkey hpre]
  exact h

/-- **Field `collKind`**: the template at a collective state, when it has a static part, is a
shuffle or an election. -/
theorem collKind_at {d : D} {t : TState} {m : Tmpl} {s : CollShape}
    (hσ : At (code L) X g (X.tr g).length d) (hc : siteCls d.site = .coll)
    (hat : (code L g).AtD d t) (hinv : (code L g).inv d)
    (hout : out kernel Assumptions.all L g t = .ev m) (hs : tmplShape m = some s) :
    s.tag ≤ 1 := by
  have hp := collAll_le _ (coll_pc hc).1
  have hI := (stage hpre hX hg le_rfl hσ).of_pc_startup (by omega)
  exact Startup.collKind_startup hpre hg hI (coll_site hc) hat hinv hout hs

/-! ### Matrix events -/

/-- **Field `matrixShape`**: at a thread's last state, when it is at a matrix event, the
template is undefined behaviour or the matrix event of the instruction whose ordinal among the
182 matrix instructions is the number of the thread's matrix events modulo 182. -/
theorem matrixShape_at {d : D} {t : TState} {m : Tmpl}
    (hσ : At (code L) X g (X.tr g).length d) (hm : siteCls d.site = .matrix)
    (hat : (code L g).AtD d t) (hout : out kernel Assumptions.all L g t = .ev m) :
    (∃ f, m = .ub f) ∨
      ∃ pc op own k, Top.matrixSites[(X.tr g).countP isMatrix % 182]? = some (pc, op) ∧
        t.pc = pc ∧ m = .matrix op own k := by
  have hp := matrix_pc_range hm
  obtain ⟨-, j0, s0, -, -, -, hI⟩ :=
    (stage hpre hX hg le_rfl hσ).of_pc_compute (by omega) (by omega)
  exact Compute.matrixShape_compute hpre hg hI hm hat hout

/-- **Field `matrixPrev`**: the event before a matrix event never blocks. -/
theorem matrixPrev_at {d : D} (hσ : At (code L) X g (X.tr g).length d)
    (hm : siteCls d.site = .matrix) {q : Event}
    (hq : X.get (g, (X.tr g).length - 1) = some q) : Unblocking q.kind := by
  have hp := matrix_pc_range hm
  obtain ⟨-, j0, s0, past, -, hin, hI⟩ :=
    (stage hpre hX hg le_rfl hσ).of_pc_compute (by omega) (by omega)
  exact Compute.matrixPrev_compute hpre hX hg past.state hin hσ hI hm hq

/-! ### A stopped machine -/

/-- **The event before a machine's stop never blocks**: an event of a launched thread, other
than its `ret`, along which the machine's successor is `none` is no `bar.sync` and no
bulk-group wait. -/
theorem dead_unblocking {i : Nat} {d : D} {e : Event} (he : X.get (g, i) = some e)
    (hd : At (code L) X g i d) (hn : Thread.next L g d e = none)
    (hx : ∀ pc, e ≠ ⟨pc, .exit⟩) : Unblocking e.kind := by
  have hfire := site_fires (sounds hpre) hX he hd
  have hcases := dead_cases hpre hX hg he hd hn hx
  have hrange : 387 ≤ d.site.pc ∧ d.site.pc ≤ 3112 := by
    rcases hcases with ⟨j0, hI⟩ | ⟨j0, hI⟩ | ⟨-, j0, hI⟩ | ⟨-, hI⟩
    · have := pc_conversion hI
      omega
    · have := pc_carryLoad hI
      omega
    · have := pc_compute hI
      omega
    · have := pc_store_inv hI
      omega
  have hconv : d.site.pc = 621 → ∃ j0, Conversion.Inv P X g j0 i d := by
    intro h
    rcases hcases with hI | ⟨j0, hI⟩ | ⟨-, j0, hI⟩ | ⟨-, hI⟩
    · exact hI
    · have := pc_carryLoad hI
      omega
    · have := pc_compute hI
      omega
    · have := pc_store_inv hI
      omega
  have hstore : d.site.pc = 3093 → Store.Inv P X g i d := by
    intro h
    rcases hcases with ⟨j0, hI⟩ | ⟨j0, hI⟩ | ⟨-, j0, hI⟩ | ⟨-, hI⟩
    · have := pc_conversion hI
      omega
    · have := pc_carryLoad hI
      omega
    · have := pc_compute hI
      omega
    · exact hI
  refine Compute.unblocking_of_fired hfire ?_ ?_
  · intro hk
    obtain ⟨j, hj⟩ := site_of_bar hk
    obtain ⟨site, w, p, x⟩ := d
    obtain rfl : site = .bar j := hj
    by_cases h4 : j = 4
    · subst h4
      obtain ⟨j0, pos, hr, -⟩ := hconv rfl
      have hs : Site.bar 4 = pos.site := hr.site
      cases pos with
      | fence => cases hs
      | ld j u => cases hs
      | st j u => cases hs
      | bar jj =>
        have hv : (4 : Nat) = 3 + jj.val := congrArg Fin.val (Site.bar.inj hs)
        obtain rfl : jj = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
        obtain ⟨d0, h1, -⟩ := Conversion.st_bar_1 hpre hg hr
        have h2 := (Thread.next_bar_4 w p x e).symm.trans hn
        rw [h1] at h2
        cases h2
    · by_cases h7 : j = 7
      · subst h7
        have h3113 : (Site.bar 7).pc = 3113 := rfl
        have := hrange.2
        dsimp only at this
        omega
      · obtain ⟨d', hd'⟩ := next_bar_some (L := L) (g := g) j h4 h7 w p x e
        rw [hd'] at hn
        cases hn
  · intro hk
    obtain ⟨j, hj⟩ := site_of_bulkWait hk
    obtain ⟨site, w, p, x⟩ := d
    obtain rfl : site = .bulkWait j := hj
    fin_cases j
    · have hI := hstore rfl
      obtain ⟨pos, hr, -, -, hnx⟩ := Store.store_good hpre hX hg he hd hI
      rcases hnx with ⟨d', hd'⟩ | ⟨hread, -⟩
      · rw [hd'] at hn
        cases hn
      · have hs : Site.bulkWait 0 = pos.site := hr.site
        cases pos <;> first | (cases hs; done) | cases hread
    · have h2 := (Thread.next_bulkWait_1 w p x e).symm.trans hn
      cases h2

/-- **Field `deadReleased`**: a pending thread whose machine has stopped is released, given
that the thread has no undefined-behaviour event (its machine then stopped at its last event,
which never blocks). -/
theorem deadReleased_at (hub : ∀ k, NoUb X g k) (hp : Frame.Pending L X g)
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = none) : Step.Released L X g := by
  obtain ⟨i, d, hi, hd, hnone⟩ := Frame.first_stop (tracked hpre hX) hg hσ
  obtain ⟨e, he⟩ : ∃ e, X.get (g, i) = some e := ⟨_, List.getElem?_eq_getElem hi⟩
  have hlast : i + 1 = (X.tr g).length := by
    by_contra hne
    have hlt : i + 1 < (X.tr g).length := by omega
    obtain ⟨e', he'⟩ : ∃ e', X.get (g, i + 1) = some e' := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨d', hd'⟩ := Frame.event_state (sounds hpre) hX (tracked hpre hX) he'
      fun pc f h => hub (i + 2) (i + 1) (by omega) pc f (h ▸ he')
    rw [hnone] at hd'
    cases hd'
  have hn : Thread.next L g d e = none := by
    rw [Frame.stateAt_succ he, hd] at hnone
    exact hnone
  have hq : X.get (g, (X.tr g).length - 1) = some e := by
    rw [← hlast]
    exact he
  have hx : ∀ pc, e ≠ ⟨pc, .exit⟩ := by
    rintro pc rfl
    refine hp.2.2 pc ?_
    rw [List.getLast?_eq_getElem?]
    exact hq
  exact released_of_unblocking hq (dead_unblocking hpre hX hg he hd hn hx)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Progress

end

public section

/-!
# The progress contract of the reference layer, for every consistent execution

The two deliverables of the reference layer for progress and termination
(`RefProgress` and the initial rank bound), for the numbers `nums P L` and the
bound `bound P` of `ProgressNums.lean`:

    theorem refProgress (hpre : Pre P L mem0)
        (hX : Consistent L kernel Assumptions.all mem0 X)
        (hub : ∀ g k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) :
        RefProgress L mem0 X (nums P L)

    theorem init (hpre : Pre P L mem0) :
        ∀ g < L.threads, rank (nums P L) g (Thread.code L g).init ≤ bound P

`Contracts.tiles` holds by definition: `(nums P L).tiles g = ctaTiles P (g / L.block)`
(`Progress.nums_tiles`, proved by `rfl`).

**The one hypothesis beside the precondition and consistency** is `hub`: the execution has no
undefined-behaviour event. It is the three no-undefined-behaviour fields of `Top.DirectFacts`
in one statement (`Ref/Assembly/DirectNoUb.lean: Direct.noUb` proves it from the value layer's
data conditions; it does not depend on the progress contract). It is needed because the Store
phase and the epilogue state their invariant only when no undefined-behaviour event precedes
the position, and because a step along an undefined-behaviour event is in no phase's ledger.

**Where each of the 26 fields comes from** (`…_at` are the per-thread statements of the three
files before this one; a position beyond the thread's trace has the state and the events of
the last position, `Progress.clamp`):

| field | proof |
|---|---|
| `tracked` | `Tracked.lean: tracked` |
| `tile_le`, `tile_matrix` | `ProgressState.lean: tile_le_at`, `tile_matrix_at` |
| `tile_start`, `tile_end` | by the definition of the tile index |
| `bar0`, `bar8`, `coll`, `matrix` | `bar0_at`, `bar8_at`, `coll_at`, `matrix_at` |
| the five arrival bounds `arrLoadEmpty` … `arrState` | `arrLoadEmpty_at` … `arrState_at` |
| `barStep`, `left_dec` | `ProgressStep.lean: barStep_at`, `left_dec_at` |
| `exitAt` | `Ref.exit_site_pc` (the exit is fired at the exit site only) |
| `poll`, `pollStage` | `poll_at`, `pollStage_at` |
| `collShape`, `collKind` | `ProgressLast.lean: collF`, `collEvent_at`, `collTmpl_at`, … |
| `deadReleased`, `matrixShape`, `matrixPrev` | `deadReleased_at`, `matrixShape_at`, … |
| `region` | `Sites.lean: region` |
| `collAt` | `collAt_at` |
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC PTX.V5.Progress
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (ctaTiles)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`Contracts.tiles`**: the tile count of the numbers is the tile count of the thread's
block in the specification. -/
theorem Progress.nums_tiles (P : Params) (L : Launch) (g : Nat) :
    (nums P L).tiles g = ctaTiles P (g / L.block) := rfl

/-- **The progress contract of the reference layer**, for a consistent execution without an
undefined-behaviour event. -/
theorem refProgress (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hub : ∀ g k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) :
    Proof.Progress.RefProgress L mem0 X (nums P L) := by
  have hu : ∀ g k, NoUb X g k := fun g _ i _ pc f => hub g i pc f
  refine
    { tracked := tracked hpre hX
      tile_le := ?_, tile_start := ?_, tile_end := ?_, tile_matrix := ?_, bar0 := ?_,
      bar8 := ?_, coll := ?_, matrix := ?_, arrLoadEmpty := ?_, arrStoreFull := ?_,
      arrLoadFull := ?_, arrStoreEmpty := ?_, barStep := ?_, exitAt := ?_, poll := ?_,
      collShape := ?_, collKind := ?_, deadReleased := ?_, matrixShape := ?_,
      matrixPrev := ?_, left_dec := ?_, region := ?_, collAt := ?_, pollStage := ?_,
      arrState := ?_ }
  · intro g k d hg hσ
    obtain ⟨K, hK, hσK, -⟩ := Progress.clamp hσ
    exact Progress.tile_le_at hpre hX hg (hu g) hK hσK
  · intro g k d _ _ h
    exact Progress.tileNum_start h
  · intro g k d _ _ h
    exact Progress.tileNum_end h
  · intro g k d hg hσ hm
    obtain ⟨K, hK, hσK, -⟩ := Progress.clamp hσ
    exact Progress.tile_matrix_at hpre hX hg hK hσK hm
  · intro g k d hg hσ
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.bar0_at hpre hX hg (hu g) hK hσK
  · intro g k d hg hσ hr
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.bar8_at hpre hX hg (hu g) hK hσK (by rwa [← Progress.role_eq hpre])
  · intro g k d hg hσ
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.coll_at hpre hX hg hK hσK
  · intro g k d hg hσ hr
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.matrix_at hpre hX hg (hu g) hK hσK (by rwa [← Progress.role_eq hpre])
  · intro g k d hg hσ hr s
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.arrLoadEmpty_at hpre hX hg (hu g) hK hσK
      (by rwa [← Progress.role_eq hpre]) s
  · intro g k d hg hσ hr o
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.arrStoreFull_at hpre hX hg (hu g) hK hσK
      (by rwa [← Progress.role_eq hpre]) o
  · intro g k d hg hσ hgl s
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.arrLoadFull_at hpre hX hg (hu g) hK hσK hgl s
  · intro g k d hg hσ hgl o
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.arrStoreEmpty_at hpre hX hg (hu g) hK hσK hgl o
  · intro g k pc id cnt m d d' hg hσ he hσ'
    exact Progress.barStep_at hpre hX hg (hu g) he hσ hσ'
  · intro g k pc d _ hσ he
    exact (exit_site_pc (sounds hpre) hX he hσ rfl).2
  · intro g k d hg hσ hp
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.poll_at hpre hX hg (hu g) hK hσK hp
  · exact ⟨Progress.collF, Progress.collF_full,
      fun hg hσ he hc => Progress.collEvent_at hpre hX hg hσ he hc,
      fun hg hσ hc hat hinv hout => Progress.collTmpl_at hpre hX hg hσ hc hat hinv hout⟩
  · intro g d t m s hg hσ hc hat hinv hout hs
    exact Progress.collKind_at hpre hX hg hσ hc hat hinv hout hs
  · intro g hp hσ
    exact Progress.deadReleased_at hpre hX hp.1 (hu g) hp hσ
  · intro g d t m hg hσ hm hat hout
    exact Progress.matrixShape_at hpre hX hg hσ hm hat hout
  · intro g d hg hσ hm q hq
    exact Progress.matrixPrev_at hpre hX hg hσ hm hq
  · intro g k d d' e hg he hσ hn
    exact Progress.left_dec_at hpre hX hg (hu g) he hσ hn
  · intro g k d hg hσ
    have h := region hpre hX hg hσ
    rw [← Progress.role_eq hpre] at h
    exact h
  · intro g k d hg hσ hc
    obtain ⟨K, hK, hσK, -⟩ := Progress.clamp hσ
    exact Progress.collAt_at hpre hX hg hK hσK hc
  · intro g k d hg hσ hp t ins e o hat hc hf q ok acq sc
    obtain ⟨K, hK, hσK, -⟩ := Progress.clamp hσ
    exact Progress.pollStage_at hpre hX hg (hu g) hK hσK hp hat hc hf q ok acq sc
  · intro g k d hg hσ hgl hpc
    obtain ⟨K, hK, hσK, htake⟩ := Progress.clamp hσ
    rw [htake]
    exact Progress.arrState_at hpre hX hg hK hσK hgl hpc

set_option maxRecDepth 8000 in
/-- **The bound on the counted events of a thread at its first state** (`Contracts.init`): the
first state is a state of the startup phase, whose events left are at most `400 + 100 N`, and
the tiles of the thread's sequence are at most those of a sequence as long as the batch. -/
theorem init (hpre : Pre P L mem0) :
    ∀ g < L.threads, Proof.Progress.rank (nums P L) g (Thread.code L g).init ≤ bound P := by
  intro g _
  rw [Proof.Progress.rank, show (nums P L).left = Progress.leftNum P from rfl]
  have hinit : (Thread.code L g).init = Thread.init L g := rfl
  obtain ⟨pos, hr, -⟩ := Startup.st_init (P := P) (L := L) (g := g) hpre
  have hp : (Thread.code L g).init.site.pc ≤ 384 := by
    rw [hinit, hr.site]
    exact startup_pos_pc pos
  have h1 := Startup.leftOf_le (g := g) hpre (Thread.code L g).init
  have hlen : P.length (seqOf P g) ≤ P.total := by
    have := Producer.len_le hpre g
    omega
  have ht : tiles (P.length (seqOf P g)) ≤ tiles P.total := by
    unfold tiles
    omega
  rw [Progress.leftNum_startup (by omega)]
  unfold bound
  omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

end
