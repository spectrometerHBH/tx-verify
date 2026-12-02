-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.BlockSum.Spec
public import Kernels.BlockSum.Assumptions
public import Lemmas.V5.Kernel.Descent
public import Lemmas.V5.Core.Values
public import Lemmas.Kernel.Goals
public import Lemmas.Exec.Execution.NoBarArrive
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Pure-PCC v5.3 contracts for `block_sum`

State-free, PC-free, register-free, AST-free interface between the thread refinement layer (`Ref/`)
and all upper layers (`Protocol/`, `Safety/`, `Progress/`, `Result/`, `Values`, `Bound`). -/

namespace PTX.Kernels.BlockSum.Proof
open PTX PTX.Proof

noncomputable section

/-- The event sites of a thread. -/
inductive Site where
  /-- The load of the input `A[g]`. -/
  | input
  /-- The store of the input to the thread's shared cell. -/
  | share
  /-- The CTA barrier. -/
  | bar
  /-- A read of a shared cell in the reduction loop. -/
  | sum
  /-- The store of the sum to `B[c]`. -/
  | out
  | exit
  deriving DecidableEq

/-- Abstract PC table for the six event sites, instantiated from `Cert.lean` in `Ref/`. -/
structure SitePcs where
  load0 : Nat
  store0 : Nat
  bar0 : Nat
  load1 : Nat
  store1 : Nat
  exit0 : Nat

def SitePcs.pc (P : SitePcs) : Site → Nat
  | .input => P.load0 | .share => P.store0 | .bar => P.bar0
  | .sum => P.load1 | .out => P.store1 | .exit => P.exit0

/-- Abstract state of a thread before an event. -/
structure D where
  site : Site
  /-- The loaded input. -/
  v : Value := PTX.V5.Core.b32 0
  /-- The loop index: the shared cells read so far. -/
  i : Nat := 0
  /-- The accumulator register. -/
  acc : Value := PTX.V5.Core.b32 0
  /-- The sum the accumulator holds, as the ideal rule reads it. -/
  s : EReal := 0

/-- The state invariant of a followed abstract state. -/
structure Inv (d : D) : Prop where
  share : d.site = .share → d.v.bytes = 4
  sum : d.site = .sum → d.i < 256 ∧ Assumption.readEReal .f32 d.acc = some (.ok d.s)
  out : d.site = .out → d.acc = Assumption.erealValue .f32 d.s ∧ d.i = 256

/-- The extended-real reading of the bytes of a 4-byte read, if the ideal rule takes the add. -/
def readVal (bs : List (Option Byte)) : Option EReal :=
  match rebuild 3 bs with
  | .ok v => match Assumption.readEReal .f32 v with
    | some (.ok y) => some y
    | _ => none
  | .error _ => none

/-- The extended-real reading a read event adds to the accumulator (`0` for any other event). -/
def rdVal : Option Event → EReal
  | some ⟨_, .rd _ bs⟩ => (readVal bs).getD 0
  | _ => 0

/-- The position of a state's event in its thread's trace: the input load, the shared store and
the barrier are events 0, 1 and 2, the read of cell `i` is event `3 + i`, the output store event
259, and the exit follows the barrier or the output store. -/
def D.idx (g : Nat) (d : D) : Nat :=
  match d.site with
  | .input => 0 | .share => 1 | .bar => 2 | .sum => 3 + d.i | .out => 259
  | .exit => if g % 256 = 0 then 260 else 3

/-- The event of a state's site. -/
def SiteEvent (P : SitePcs) (A B : Nat) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .input => ∃ bs, e = ⟨P.load0, .rd { loc := gl (A + 4 * g), size := 4 } bs⟩
  | .share => e = ⟨P.store0,
      .wr { loc := sh (g / 256) (L.sharedBase + 4 * (g % 256)), size := 4 } d.v.toBytes⟩
  | .bar => e = ⟨P.bar0, .bar 0 none⟩
  | .sum => ∃ bs, e =
      ⟨P.load1, .rd { loc := sh (g / 256) (L.sharedBase + 4 * d.i), size := 4 } bs⟩
  | .out => e = ⟨P.store1,
      .wr { loc := gl (B + 4 * (g / 256)), size := 4 } (Assumption.erealValue .f32 d.s).toBytes⟩
  | .exit => e = ⟨P.exit0, .exit⟩

/-- Bytes a site's read returned that stop the thread: no 4-byte value for the input load; for a
read of the reduction loop, no extended-real reading, or an add the ideal rule declines. -/
def BadRead (d : D) (bs : List (Option Byte)) : Prop :=
  (d.site = .input ∧ ∀ v, rebuild 3 bs = .ok v → v.bytes ≠ 4) ∨
    (d.site = .sum ∧ ∀ y, readVal bs = some y → Assumption.addEReal d.s y = none)

/-- Per-thread refinement contract for an execution, parameterized by abstract site PCs. -/
structure ThreadFacts (P : SitePcs) (A B : Nat) (L : Launch) (mem0 : Mem0) (X : Execution) where
  /-- The abstract state of thread `g` before its `k`-th event. -/
  stateAt : Nat → Nat → Option (Option D)
  /-- Every thread starts at the input site. -/
  stateAt_zero : ∀ g, stateAt g 0 = some (some { site := .input })
  /-- A stopped machine stays stopped. -/
  stateAt_none_le : ∀ {g j k : Nat}, j ≤ k → stateAt g j = none → stateAt g k = none
  /-- Every launched thread is followed by its machine at each index. -/
  tracked : ∀ g k, g < L.threads → stateAt g k ≠ some none
  /-- Every event fires from a followed state, or is undefined behaviour after the machine
  stopped. -/
  state_cases : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e →
    (∃ d, stateAt g k = some (some d)) ∨ (stateAt g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩)
  /-- A followed state satisfies its invariant. -/
  inv : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt g k = some (some d) → Inv d
  /-- An event of a followed thread is its state's event. -/
  event : ∀ {g k : Nat} {e : Event} {d : D}, g < L.threads → X.get (g, k) = some e →
    stateAt g k = some (some d) → SiteEvent P A B L g d e
  /-- A followed state's event is at its position. -/
  index : ∀ {g k : Nat} {d : D}, g < L.threads → k ≤ (X.tr g).length →
    stateAt g k = some (some d) → k = d.idx g
  /-- Only thread 0 of a CTA reduces. -/
  reducer : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt g k = some (some d) →
    (d.site = .sum ∨ d.site = .out) → g % 256 = 0
  /-- After the input load, the loaded value is what its bytes rebuild to. -/
  input : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt g k = some (some d) →
    d.site ≠ .input → ∃ bs, X.get (g, 0) =
      some ⟨P.load0, .rd { loc := gl (A + 4 * g), size := 4 } bs⟩ ∧ rebuild 3 bs = .ok d.v
  /-- In the reduction loop and at the output store, the sum is that of the cells read. -/
  sum : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt g k = some (some d) →
    (d.site = .sum ∨ d.site = .out) → d.s = ∑ j ∈ Finset.range d.i, rdVal (X.get (g, 3 + j))
  /-- The machine stops only at the exit or after a read whose bytes stop the thread. -/
  dead : ∀ {g k : Nat}, g < L.threads → k ≤ (X.tr g).length → stateAt g k = none →
    ∃ j d e, j < k ∧ stateAt g j = some (some d) ∧ X.get (g, j) = some e ∧
      (d.site = .exit ∨ ∃ pc a bs, e = ⟨pc, .rd a bs⟩ ∧ BadRead d bs)
  /-- Undefined behaviour comes after the machine stopped. -/
  ub : ∀ {g k pc : Nat} {f : Fault}, g < L.threads → X.get (g, k) = some ⟨pc, .ub f⟩ →
    stateAt g k = none
  /-- The barrier instruction is aligned. -/
  bar_aligned : kernel.alignedAt P.bar0 = true
  /-- The kernel has no `bar.arrive` instruction. -/
  noBarArrive : kernel.NoBarArrive
  /-- Every thread performs at most 263 counted events. -/
  count_le : ∀ g < L.threads, (X.tr g).countP Event.counts ≤ 263
  /-- A pending thread whose last event is not an unready barrier extends the execution. -/
  plain_extends : ¬ HasUb X → ∀ {g : Nat}, V5.Frame.Pending L X g →
    (∀ id count pc, X.IsBarrier (g, (X.tr g).length - 1) id count pc →
      Ready L X (g, (X.tr g).length - 1)) →
    ∃ Y, Consistent L kernel [Assumptions.idealAdd] mem0 Y ∧ X.le Y ∧ X.size L < Y.size L

end

end PTX.Kernels.BlockSum.Proof
