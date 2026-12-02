-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Kernels.FlashKdaFwd.Proof.Ref.Conversion_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.PointerRunProofsV5
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Producer_Loads
import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Lemmas.V5.Progress.Warp
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf)
open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)

section

public section

/-! # The CarryLoad phase of the reference layer: entry and exit (statements)

The CarryLoad phase is the stretch of the program from instruction 622 to 1402, between the
conversion loop and the tile loops. A *compute thread* (thread index in its block below 128)
executes 128 generic `ld.b32` there (instructions 765, 770, …, 1400: the sites `load_31` to
`load_158`), each through a swizzled shared pointer: it loads its 128 entries of the FP32 state
into its *carry registers*, which it keeps across the tile loop. Every thread then executes
`fence.proxy.async.shared::cta` (instruction 1401, the site `fenceProxy_1`: the fence that the
verified artifact adds to the upstream kernel) and `bar.sync 0` (instruction 1402, the site
`bar_5`). Its boundary with the other phases:

* **entry** (`Entry`, `In`): the exit of the Conversion phase (`Conversion.Exit`,
  `Conversion.Out`), the state after the transition of the `bar.sync 0` at 621: a compute
  thread is at its first carry load (`load_31`, instruction 765) with the base pointer of the
  carry loads in `%rd4` and the address of the first load in `%rd116`; a thread of the load or
  the store warp is at the proxy fence (`fenceProxy_1`). The local code 622 to 764 belongs to
  the transition of the barrier at 621 and is evaluated by the Conversion phase.
* **exit** (`Exit`, `Out`): the state at `bar_5` (instruction 1402), *before* the barrier's
  event. It is the entry of the tile loop of the thread's role (`Compute.In`,
  `Producer.Entered`, `Store.In`; `Links.lean` proves the three). The phase writes no control
  register, so the exit state holds the registers the startup phase left (`Conversion.Keep`).

**The ledger** is the startup's (`Startup.Led`: counts by kind of the thread's earlier events).
The phase makes no counted event before its exit: at every state of the phase and at the exit
the ledger is `Conversion.ledExit g`, with five `bar.sync 0`. The barrier at 1402 is the sixth.

**The fence.** The exit condition also says that the event before the exit state is the proxy
fence of instruction 1401 (`FenceBefore`): the protocol layer orders the generic reads of the
state buffer (the conversion loop, the carry loads) before the tile loads through "the sixth
`bar.sync 0` of a thread directly follows a proxy fence of the same thread".

Abbreviations: `W n` is the 64-bit word of the number `n`; a register is named by its id in
the generated thread machine (`%rdN` is `2246 + N`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion (Keep sptr swzN carryBase)

noncomputable section

/-! ### The entry -/

/-- **The entry condition of the CarryLoad phase**: the exit of the Conversion phase. A compute
thread is at its first carry load (`load_31`, instruction 765) with the base pointer of the
carry loads in `%rd4` (slot 2250) and the swizzled address of the first load in `%rd116` (slot
2362); a thread of the load or the store warp is at the proxy fence of instruction 1401. -/
abbrev Entry (P : Params) (g : Nat) (d : D) : Prop := Conversion.Exit P g d

/-- The entry condition before the thread's event `k`, with the ledger (five `bar.sync 0`). -/
abbrev In (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop := Conversion.Out P X g k d

/-! ### The exit -/

/-- **The state at the exit of the CarryLoad phase**: the site `bar_5` (instruction 1402),
before its event, with the registers that the phases from the startup's exit on never write
(`Conversion.Keep`: the thread and warp index, the pointer to the offsets array, the six role
flags, `%cluster_ctarank`, the results of the scan of the offsets array, the flag of the
election at instruction 312). These are the control registers the three tile loops read. -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  keep : Keep P g d
  site : d.site = .bar 5

/-- **The number of events of the CarryLoad phase of a thread**: the 128 carry loads and the
proxy fence for a compute thread, the proxy fence alone for a thread of the load or the store
warp. The exit state is the state before the event with this ordinal after the entry. -/
@[expose]
def len (g : Nat) : Nat := if tid g < 128 then 129 else 1

/-- **The ledger at the exit**: the ledger of the entry (the phase's loads and its fence are in
no counted class): five `bar.sync 0`, the startup's `mbarrier.init`, arrival and tensor load
issues, one successful poll, three shuffles. -/
@[expose]
def ledExit (g : Nat) : Startup.Led := Conversion.ledExit g

/-- **The event before position `k` of thread `g` is the proxy fence of instruction 1401**
(`fence.proxy.async.shared::cta`). -/
@[expose]
def FenceBefore (X : Execution) (g k : Nat) : Prop :=
  0 < k ∧ X.get (g, k - 1) = some ⟨1401, .fenceProxy (.async (some (.shared .cta))) none⟩

/-- **The exit condition of the CarryLoad phase** before the thread's event `k`: the state at
`bar_5` with the kept registers, the ledger with five `bar.sync 0`, and the proxy fence as the
event before. -/
@[expose]
def Out (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop :=
  Exit P g d ∧ Startup.ledOf ((X.tr g).take k) = ledExit g ∧ FenceBefore X g k

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end

public section

/-! # The constants of the 128 carry loads

Generated from the frozen PTX: carry load `j` (instruction `765 + 5 j`) reads through the
pointer `swizzle (%rd4 + kTab[j])`, where `%rd4` is the base pointer of the thread's carry
loads. The constant is 32768 (the offset of the FP32 state buffer in the block's shared window)
plus four times an element offset; in the order of the loads it is
`32768 + 8192 (j / 16) + 512 (j / 8 % 2) + 256 (j / 4 % 2) + 4096 (j % 4 / 2) + 32 (j % 2)`
(`kOf_eq`). The table agrees with `Gen/Tables/matrix_table.json` (key `carries`:
`buffer_offset + 32768` of the register loaded at that instruction) and with the value layer's
`Values.Ends.carryTable`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

/-- **The constants of the carry loads**, in the order of the loads: what the instruction
`add.s64` before load `j` adds to the base pointer `%rd4`. -/
@[expose]
def kTab : List Nat :=
  [32768, 32800, 36864, 36896, 33024, 33056, 37120, 37152, 33280, 33312, 37376, 37408, 33536,
   33568, 37632, 37664, 40960, 40992, 45056, 45088, 41216, 41248, 45312, 45344, 41472, 41504,
   45568, 45600, 41728, 41760, 45824, 45856, 49152, 49184, 53248, 53280, 49408, 49440, 53504,
   53536, 49664, 49696, 53760, 53792, 49920, 49952, 54016, 54048, 57344, 57376, 61440, 61472,
   57600, 57632, 61696, 61728, 57856, 57888, 61952, 61984, 58112, 58144, 62208, 62240, 65536,
   65568, 69632, 69664, 65792, 65824, 69888, 69920, 66048, 66080, 70144, 70176, 66304, 66336,
   70400, 70432, 73728, 73760, 77824, 77856, 73984, 74016, 78080, 78112, 74240, 74272, 78336,
   78368, 74496, 74528, 78592, 78624, 81920, 81952, 86016, 86048, 82176, 82208, 86272, 86304,
   82432, 82464, 86528, 86560, 82688, 82720, 86784, 86816, 90112, 90144, 94208, 94240, 90368,
   90400, 94464, 94496, 90624, 90656, 94720, 94752, 90880, 90912, 94976, 95008]

/-- The constant of carry load `j` (0 for `j ≥ 128`). -/
@[expose]
def kOf (j : Nat) : Nat := kTab.getD j 0

/-- The constants in closed form: the order of the loads enumerates, from the slowest index to
the fastest, the key block, the value block, the half and the accumulator register of the
entry. -/
theorem kOf_eq : ∀ j < 128, kOf j =
    32768 + 8192 * (j / 16) + 512 * (j / 8 % 2) + 256 * (j / 4 % 2) + 4096 * (j % 4 / 2) +
      32 * (j % 2) := by
  decide +kernel

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

/-! # The reference invariant of the CarryLoad phase (instructions 622 to 1402): statement

**How the code is laid out.** After the second `bar.sync 0` of the conversion (621) a compute
thread executes 128 loads, load `j` at instruction `765 + 5 j`:

    add.s64 %rdA, %rd4, K j      the base pointer of the thread moved by the constant `kOf j`
    shr.u64, and.b64, xor.b64    the swizzle of the moved address
    ld.b32  %r, [%rdD]           the generic load of four bytes into the carry register

so the phase has 130 sites: the loads `load_31` to `load_158`, the proxy fence `fenceProxy_1`
(1401) and the barrier `bar_5` (1402). The four pointer instructions of load `j + 1` are local
code between load `j` and load `j + 1`: in the thread machine they are the transition of load
`j`, which continues only if the moved pointer stays inside the shared window (the run's
condition). A thread of the load or the store warp enters at the fence.

**Positions.** A position (`Pos`) is a site of the phase before the exit: `ld j` (carry load
`j < 128`) or `fence`. The state at `bar_5` is the exit (`Interface.lean: Exit`), which is the
entry of the tile loops; it is not a position.

**The invariant** (`Inv`) of a state before the thread's event `k`, for a thread that entered
the phase at its event `k0`: a position; the registers that no code of the phase writes
(`Conversion.Keep`) and, at a load, the role fact (a compute thread) and the two opaque slots
that hold generic pointers, in closed form (`AtPos`: the base pointer `%rd4`, and the pointer
of the load, the swizzled address of the base plus the load's constant); the ledger of the
first `k` events, which is the entry's (five `bar.sync 0`); and the number of events since the
entry (`k = k0 + done pos`), so that the position, and with it the entry a load reads, is a
function of the event's index.

The invariant says nothing about the values of the carry registers: they are opaque data of
the thread machine (the value layer follows them, `Proof/Values/Ends/CarryLoad.lean`).

Abbreviations: `W n` is the 64-bit word of `n`; `sptr g a` is the generic pointer to address
`a` of the shared window of the thread's own block; `swzN` is the kernel's swizzle of an
address (bit 4 is flipped when bit 7 is set); `carryBase P g` is the address the base pointer
`%rd4` of thread `g` holds: the shared base plus `1024 warp + 64 (lane % 4) + 4 (lane / 4)`
(all three from `Conversion/Interface.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion (Keep sptr swzN carryBase)

noncomputable section

/-! ### The sites and registers of the 128 loads -/

/-- **The site of carry load `j`** (`load_31` to `load_158`), and for `j ≥ 128` the site after
the last load (the proxy fence at instruction 1401). The value layer's `Values.Ends.carrySite`
is the same function. -/
@[expose]
def ldSite (j : Nat) : Site := if h : j < 128 then .load ⟨31 + j, by omega⟩ else .fenceProxy 1

/-- The opaque slot of the pointer that carry load `j` reads through (`%rd116`, `%rd120`, …:
register `%rd(116 + 4 j)`). -/
@[expose]
def ptrReg (j : Nat) : Nat := 2362 + 4 * j

/-- The opaque slot of the carry register that load `j` writes (`%r1907` down to `%r1812` for
the first 96 loads, then `%r1908` up to `%r1939`). -/
@[expose]
def dstReg (j : Nat) : Nat := if j < 96 then 2213 - j else 2118 + j

/-- **The address carry load `j` of thread `g` reads**: the swizzled address of the thread's
base pointer plus the constant of the load. -/
@[expose]
def ldAddr (P : Params) (g j : Nat) : Nat := swzN (carryBase P g + kOf j)

/-! ### Positions -/

/-- The sites of the CarryLoad phase before its exit: the 128 carry loads of a compute thread
and the proxy fence. -/
inductive Pos where
  | ld (j : Fin 128)
  | fence
deriving instance @[expose] DecidableEq for Pos

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .ld j => ldSite j.val
  | .fence => .fenceProxy 1

/-- **The registers at a position.** At carry load `j`: the thread is a compute thread, the
slot of `%rd4` holds the base pointer of the thread's carry loads, and the slot of the load's
pointer register holds the pointer to the address the load reads. At the fence nothing is
needed (the kept registers are in `RefAt`). -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  | .ld j, d => tid g < 128 ∧ d.x 2250 = sptr g (carryBase P g) ∧
      d.x (ptrReg j.val) = sptr g (ldAddr P g j.val)
  | .fence, _ => True

/-- **The reference invariant of a state at a position**: the site, the registers the phase
never writes, the position's registers. -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  keep : Keep P g d
  pos : AtPos P g pos d

/-! ### The number of events and the invariant -/

/-- **The number of events of the phase before a position**: `j` at carry load `j`; at the
fence, the 128 loads of a compute thread and none of a thread of the load or the store warp. -/
@[expose]
def done (g : Nat) : Pos → Nat
  | .ld j => j.val
  | .fence => if tid g < 128 then 128 else 0

variable (P : Params) (X : Execution) (g : Nat)

/-- **The invariant of the CarryLoad phase** before the thread's event `k`, for a thread that
entered the phase at its event `k0`: a position with its registers, the ledger of the entry
(five `bar.sync 0`; no event of the phase before the exit is counted) and the number of events
since the entry. -/
@[expose]
def Inv (k0 k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ Startup.ledOf ((X.tr g).take k) = ledExit g ∧ k = k0 + done g pos

/-- The thread left the CarryLoad phase, which it entered at event `k0`, at or before its
event `k`: the exit condition held at event `k0 + len g`. -/
@[expose]
def Left (L : Launch) (k0 k : Nat) : Prop :=
  k0 + len g ≤ k ∧ ∃ s1, Frame.stateAt (code L) X g (k0 + len g) = some (some s1) ∧
    Out P X g (k0 + len g) s1

@[expose]
def phase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g where
  In k s := In P X g k s
  Inv k0 k s := Inv P X g k0 k s
  Out k0 j s := j = k0 + len g ∧ Out P X g j s

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end

end

section

public section

/-! # Tools of the CarryLoad phase

What the generated per-site lemmas (`Sites*.lean`) and the hand-written steps share. Nothing
here names a single site.

* `ldVal_same`: the value of a 32-bit load without extension is the value the four bytes
  rebuild to. (The machine's successor at the last carry load is written with `rebuild`, at the
  other 127 with `ldVal`; this makes them one form, `Conversion.ldNext0`.)
* `ldNext_run`, `ldNext_last`: the machine's successor at a carry load in the form
  `ldNext0 e f` ("the event is a read whose four bytes have a value `v`; the next state is
  `f v`"), from the generated equation of the site: for a load that a pointer run follows, once
  the run's condition is known to hold for every loaded value; and for the last load.
* `run_at`: the pointer run "move the base pointer by a constant, swizzle" behind a load,
  evaluated on the base pointer `sptr g a`: its condition holds whatever the load returned (the
  loaded value goes to another slot) and it leaves the pointer to the swizzled address.
* `one_eq`, `one_ne`, `two_ne`: reads of a slot file with one or two rewritten slots.
* `ldSite_pc`, `ldSite_sub`, `ldSite_last`, `ldSite_inj`, `ldSite_ne_fence`: the instruction
  (`765 + 5 j`) and the sub-step of the site of carry load `j`; different loads have different
  sites, none of them the fence.
* `kOf_range`, `carryBase_range`, `ldAddr_frame`: **the read of carry load `j` of a compute
  thread is four bytes of the FP32 state buffer** (offsets 32768 to 98304 of the window of the
  thread's block), at a multiple of four. The largest address is reached by the last lane of
  warp 3 at the load with the largest constant, and ends exactly at the end of the buffer.
* `dst_ne_base`, `ptr_ne_base`, `ptr_ne_dst`: the slots a load's transition writes (the carry
  register, the pointer of the next load) are not the slot of the base pointer.

Abbreviations: `S` is the shared base `P.sharedBase`; `sptr g a` is the generic pointer to
address `a` of the shared window of the thread's own block; `swzN` is the swizzle. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value} {e : Event} {a : Nat}

/-! ### The successor at a carry load -/

/-- The value of a 32-bit load without extension is the value its bytes rebuild to. -/
theorem ldVal_same (bs : List (Option Byte)) : ldVal .same 32 bs = rebuild 3 bs := by
  unfold ldVal extendLoaded
  cases rebuild 3 bs <;> rfl

/-- **A load whose pointer run always continues**: when the run's condition holds for every
loaded value `v` and the transition's state is `f' v`, the successor is `ldNext0 e f'`. -/
theorem ldNext_run {c : Value → Prop} {f f' : Value → D} {nx : Option (Option D)}
    (hnx : nx = ldNext e c f) (h : ∀ v, c v ∧ f v = f' v) : nx = ldNext0 e f' := by
  rw [hnx]
  unfold ldNext ldNext0
  split
  · split
    · rw [across_pos (h _).1, (h _).2]
    · rfl
  · rfl

/-- **The last load**, whose successor the machine writes with `rebuild`: the same form. -/
theorem ldNext_last {f : Value → D} {nx : Option (Option D)}
    (hnx : nx = (match e.kind with
      | .rd _ bs =>
        match rebuild 3 bs with
        | .ok v => some (some (f v))
        | .error _ => none
      | _ => none)) : nx = ldNext0 e f := by
  rw [hnx]
  unfold ldNext0
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | rd a bs =>
    simp only [ldVal_same]
    rfl
  | _ => rfl

/-- **The pointer run behind a carry load, on the base pointer.** The run "move `%rd4` by the
constant `k`, swizzle" (`hrun`: its lemma of `Thread/RunPtr.lean`), started in the file in
which the load has just written the value `v` into the slot `r` of a carry register: with the
base pointer `sptr g a` in the slot of `%rd4` and `a + k` inside the window, the run's condition
holds and the state after it has the pointer to the swizzled address of `a + k` in the slot
`ro`. -/
theorem run_at {cond : (Nat → Value) → Prop} {facts : (Nat → Value) → List (Nat × Value)}
    {ro r : Nat} {v : Value} {s s' : Site} (k : Nat)
    (hrun : ∀ {o c : Nat} {off : BitVec 64} {V : Nat → Value},
      V 2250 = .ptr 64 true (.shared o c) off → Rules.MoveOk off (k : Int) →
      cond V ∧ facts V = [(ro, .ptr 64 true (.shared o c)
        (Rules.swz (Rules.movedOff off (k : Int))))])
    (hr : r ≠ 2250) (hx : x 2250 = sptr g a) (hak : a + k < 2 ^ 32) :
    cond (valueOf ⟨s, w, p, valueEx x [(r, v)]⟩) ∧
      (⟨s', w, p, valueEx (valueEx x [(r, v)])
        (facts (valueOf ⟨s, w, p, valueEx x [(r, v)]⟩))⟩ : D) =
      ⟨s', w, p, valueEx (valueEx x [(r, v)]) [(ro, sptr g (swzN (a + k)))]⟩ := by
  have hV : valueOf ⟨s, w, p, valueEx x [(r, v)]⟩ 2250 = sptr g a := by
    rw [valueOf_opaque rfl]
    simp only [valueEx_apply, List.lookup, (beq_eq_false_iff_ne.mpr hr.symm)]
    exact hx
  obtain ⟨hc, hf⟩ := const_run k (fun h1 h2 => hrun h1 h2) hV hak
  exact ⟨hc, by rw [hf]⟩

/-! ### Reads of a rewritten slot file -/

/-- The rewritten slot. -/
theorem one_eq (x : Nat → Value) (r : Nat) (v : Value) : valueEx x [(r, v)] r = v := by
  simp only [valueEx_apply, List.lookup, beq_self_eq_true, Option.getD_some]

/-- Another slot. -/
theorem one_ne {x : Nat → Value} {r r' : Nat} {v : Value} (h : r' ≠ r) :
    valueEx x [(r, v)] r' = x r' := by
  simp only [valueEx_apply, List.lookup, (beq_eq_false_iff_ne.mpr h), Option.getD_none]

/-- A slot that neither of two rewritings touches. -/
theorem two_ne {x : Nat → Value} {r1 r2 r' : Nat} {v1 v2 : Value} (h1 : r' ≠ r1)
    (h2 : r' ≠ r2) : valueEx (valueEx x [(r1, v1)]) [(r2, v2)] r' = x r' := by
  rw [one_ne h2, one_ne h1]

/-! ### The sites -/

/-- The site of carry load `j` is at instruction `765 + 5 j`. -/
theorem ldSite_pc : ∀ j < 128, (ldSite j).pc = 765 + 5 * j := by decide +kernel

/-- The site after the last load is the proxy fence. -/
theorem ldSite_last : ldSite 128 = .fenceProxy 1 := rfl

/-- A carry load is the only event of its instruction. -/
theorem ldSite_sub {j : Nat} (hj : j < 128) : (ldSite j).sub = 0 := by
  simp only [ldSite, hj, ↓reduceDIte, Site.sub]

/-- Two carry loads with the same site are the same load. -/
theorem ldSite_inj {i j : Nat} (hi : i < 128) (hj : j < 128) (h : ldSite i = ldSite j) :
    i = j := by
  simp only [ldSite, hi, hj, ↓reduceDIte, Site.load.injEq, Fin.mk.injEq] at h
  omega

/-- The site of a carry load is not the proxy fence. -/
theorem ldSite_ne_fence {j : Nat} (hj : j < 128) : ldSite j ≠ .fenceProxy 1 := by
  simp only [ldSite, hj, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]

/-! ### The slots a load's transition writes -/

/-- The carry registers are the slots 2118 to 2245. -/
theorem dst_lt {j : Nat} (hj : j < 128) : 2118 ≤ dstReg j ∧ dstReg j < 2246 := by
  by_cases h : j < 96 <;> simp only [dstReg, h, ↓reduceIte] <;> omega

theorem dst_ne_base {j : Nat} (hj : j < 128) : dstReg j ≠ 2250 := by
  have := dst_lt hj
  omega

theorem ptr_ne_base (j : Nat) : ptrReg j ≠ 2250 := by
  unfold ptrReg
  omega

theorem ptr_ne_dst {i j : Nat} (hj : j < 128) : ptrReg i ≠ dstReg j := by
  have := dst_lt hj
  unfold ptrReg
  omega

/-! ### The addresses -/

/-- The constants are multiples of 32 between 32768 and 95008. -/
theorem kOf_range {j : Nat} (hj : j < 128) :
    32768 ≤ kOf j ∧ kOf j ≤ 95008 ∧ kOf j % 32 = 0 := by
  rw [kOf_eq j hj]
  omega

/-- The base pointer of the carry loads of a compute thread is a multiple of four at most
3292 bytes above the shared base. -/
theorem carryBase_range (hc : tid g < 128) :
    ∃ off, carryBase P g = P.sharedBase + off ∧ off ≤ 3292 ∧ off % 4 = 0 := by
  have hw := (warp_lt4_iff g).mpr hc
  have hl := lane_lt g
  exact ⟨_, rfl, by omega, by omega⟩

/-- **The read of carry load `j` of a compute thread is four bytes of the FP32 state buffer**
(offsets 32768 to 98304 of the window), at a multiple of four; and the address before the
swizzle is inside the window, which is the condition of the pointer run. -/
theorem ldAddr_frame (hpre : Pre P L mem0) (hc : tid g < 128) {j : Nat} (hj : j < 128) :
    P.sharedBase + 32768 ≤ ldAddr P g j ∧ ldAddr P g j + 4 ≤ P.sharedBase + 98304 ∧
      ldAddr P g j % 4 = 0 ∧ ldAddr P g j < 2 ^ 32 ∧ carryBase P g + kOf j < 2 ^ 32 := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain ⟨off, ho, h1, h2⟩ := carryBase_range (P := P) hc
  obtain ⟨k1, k2, k3⟩ := kOf_range hj
  unfold ldAddr
  rw [ho]
  have l1 : P.sharedBase + 32768 ≤ swzN (P.sharedBase + off + kOf j) :=
    swzN_lo (by omega) (by omega)
  have l2 : swzN (P.sharedBase + off + kOf j) + 4 ≤ P.sharedBase + 98304 :=
    swzN_hi (by omega) (by omega) (by omega)
  have l3 : swzN (P.sharedBase + off + kOf j) % 4 = 0 := swzN_mod4 (by omega)
  exact ⟨l1, l2, l3, by omega, by omega⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end

section

public section

/-! # The 128 carry loads: the machine's successor and the event, per site and as a family

Generated from the frozen PTX. Two lemmas per load `j` (instruction `765 + 5 j`, site
`load_(31 + j)`):

* `nx_j`: the successor of the thread machine across the load's event, in the form
  `ldNext0 e f` ("the event is a read whose four bytes have a value `v`, the next state is
  `f v`"). The transition of the load writes `v` into the carry register and runs the pointer
  code of the next load; the lemma evaluates that run on the base pointer `sptr g a` in the
  slot of `%rd4` (`Lib.lean: run_at` with the run's lemma `r<pc>_ptr` of `Thread/RunPtr.lean`),
  so its hypothesis is "`a` plus the next load's constant is inside the window" and the next
  state has the pointer to the swizzled address in the next pointer slot. The slot file `x`
  stays a variable: no data register is unfolded.
* `ev_j`: the event fired at the site, from the pointer `sptr g q` in the load's pointer slot:
  a read of the four bytes at `q` in the window of the thread's own block
  (`Conversion.ev_gld`).

Then the same statements once for load `j`, with the site, the registers and the constant as
functions of `j` (`ldSite`, `dstReg`, `ptrReg`, `kOf`): `next_ld`, `next_last`, `ev_ld`. Their
proofs are case analyses over `j` that apply the lemma of the site; that the functions take the
values of the program at each `j` is checked there, by evaluation. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState} {a q : Nat}

/-! ### Per site -/

/-- Carry load 0 (instruction 765, `ld.b32 %r1907, [%rd116]`): the successor. -/
theorem nx_0 (hx : x 2250 = sptr g a) (ha : a + 32800 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 31, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 32, w, p,
        valueEx (valueEx x [(2213, v)]) [(2366, sptr g (swzN (a + 32800)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r766_cond (valueOf ⟨.load 31, w, p, valueEx x [(2213, v)]⟩))
    (f := after_load_31 L g ⟨.load 31, w, p, x⟩) (Thread.next_load_31 w p x e)
    fun _ => run_at 32800 (fun h1 h2 => r766_ptr h1 h2) (by decide) hx ha

/-- Carry load 0: the event is the read of four bytes at the pointer's address. -/
theorem ev_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 31, w, p, x⟩ t) (hc : kernel.code[765]? = some ins)
    (hf : Fires 765 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2362 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨765, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2213) hf
    ((reg_x hat (r := 2362) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 1 (instruction 770, `ld.b32 %r1906, [%rd120]`): the successor. -/
theorem nx_1 (hx : x 2250 = sptr g a) (ha : a + 36864 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 32, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 33, w, p,
        valueEx (valueEx x [(2212, v)]) [(2370, sptr g (swzN (a + 36864)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r771_cond (valueOf ⟨.load 32, w, p, valueEx x [(2212, v)]⟩))
    (f := after_load_32 L g ⟨.load 32, w, p, x⟩) (Thread.next_load_32 w p x e)
    fun _ => run_at 36864 (fun h1 h2 => r771_ptr h1 h2) (by decide) hx ha

/-- Carry load 1: the event is the read of four bytes at the pointer's address. -/
theorem ev_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 32, w, p, x⟩ t) (hc : kernel.code[770]? = some ins)
    (hf : Fires 770 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2366 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨770, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2212) hf
    ((reg_x hat (r := 2366) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 2 (instruction 775, `ld.b32 %r1905, [%rd124]`): the successor. -/
theorem nx_2 (hx : x 2250 = sptr g a) (ha : a + 36896 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 33, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 34, w, p,
        valueEx (valueEx x [(2211, v)]) [(2374, sptr g (swzN (a + 36896)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r776_cond (valueOf ⟨.load 33, w, p, valueEx x [(2211, v)]⟩))
    (f := after_load_33 L g ⟨.load 33, w, p, x⟩) (Thread.next_load_33 w p x e)
    fun _ => run_at 36896 (fun h1 h2 => r776_ptr h1 h2) (by decide) hx ha

/-- Carry load 2: the event is the read of four bytes at the pointer's address. -/
theorem ev_2 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 33, w, p, x⟩ t) (hc : kernel.code[775]? = some ins)
    (hf : Fires 775 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2370 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨775, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2211) hf
    ((reg_x hat (r := 2370) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 3 (instruction 780, `ld.b32 %r1904, [%rd128]`): the successor. -/
theorem nx_3 (hx : x 2250 = sptr g a) (ha : a + 33024 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 34, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 35, w, p,
        valueEx (valueEx x [(2210, v)]) [(2378, sptr g (swzN (a + 33024)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r781_cond (valueOf ⟨.load 34, w, p, valueEx x [(2210, v)]⟩))
    (f := after_load_34 L g ⟨.load 34, w, p, x⟩) (Thread.next_load_34 w p x e)
    fun _ => run_at 33024 (fun h1 h2 => r781_ptr h1 h2) (by decide) hx ha

/-- Carry load 3: the event is the read of four bytes at the pointer's address. -/
theorem ev_3 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 34, w, p, x⟩ t) (hc : kernel.code[780]? = some ins)
    (hf : Fires 780 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2374 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨780, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2210) hf
    ((reg_x hat (r := 2374) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 4 (instruction 785, `ld.b32 %r1903, [%rd132]`): the successor. -/
theorem nx_4 (hx : x 2250 = sptr g a) (ha : a + 33056 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 35, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 36, w, p,
        valueEx (valueEx x [(2209, v)]) [(2382, sptr g (swzN (a + 33056)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r786_cond (valueOf ⟨.load 35, w, p, valueEx x [(2209, v)]⟩))
    (f := after_load_35 L g ⟨.load 35, w, p, x⟩) (Thread.next_load_35 w p x e)
    fun _ => run_at 33056 (fun h1 h2 => r786_ptr h1 h2) (by decide) hx ha

/-- Carry load 4: the event is the read of four bytes at the pointer's address. -/
theorem ev_4 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 35, w, p, x⟩ t) (hc : kernel.code[785]? = some ins)
    (hf : Fires 785 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2378 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨785, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2209) hf
    ((reg_x hat (r := 2378) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 5 (instruction 790, `ld.b32 %r1902, [%rd136]`): the successor. -/
theorem nx_5 (hx : x 2250 = sptr g a) (ha : a + 37120 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 36, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 37, w, p,
        valueEx (valueEx x [(2208, v)]) [(2386, sptr g (swzN (a + 37120)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r791_cond (valueOf ⟨.load 36, w, p, valueEx x [(2208, v)]⟩))
    (f := after_load_36 L g ⟨.load 36, w, p, x⟩) (Thread.next_load_36 w p x e)
    fun _ => run_at 37120 (fun h1 h2 => r791_ptr h1 h2) (by decide) hx ha

/-- Carry load 5: the event is the read of four bytes at the pointer's address. -/
theorem ev_5 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 36, w, p, x⟩ t) (hc : kernel.code[790]? = some ins)
    (hf : Fires 790 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2382 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨790, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2208) hf
    ((reg_x hat (r := 2382) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 6 (instruction 795, `ld.b32 %r1901, [%rd140]`): the successor. -/
theorem nx_6 (hx : x 2250 = sptr g a) (ha : a + 37152 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 37, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 38, w, p,
        valueEx (valueEx x [(2207, v)]) [(2390, sptr g (swzN (a + 37152)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r796_cond (valueOf ⟨.load 37, w, p, valueEx x [(2207, v)]⟩))
    (f := after_load_37 L g ⟨.load 37, w, p, x⟩) (Thread.next_load_37 w p x e)
    fun _ => run_at 37152 (fun h1 h2 => r796_ptr h1 h2) (by decide) hx ha

/-- Carry load 6: the event is the read of four bytes at the pointer's address. -/
theorem ev_6 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 37, w, p, x⟩ t) (hc : kernel.code[795]? = some ins)
    (hf : Fires 795 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2386 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨795, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2207) hf
    ((reg_x hat (r := 2386) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 7 (instruction 800, `ld.b32 %r1900, [%rd144]`): the successor. -/
theorem nx_7 (hx : x 2250 = sptr g a) (ha : a + 33280 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 38, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 39, w, p,
        valueEx (valueEx x [(2206, v)]) [(2394, sptr g (swzN (a + 33280)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r801_cond (valueOf ⟨.load 38, w, p, valueEx x [(2206, v)]⟩))
    (f := after_load_38 L g ⟨.load 38, w, p, x⟩) (Thread.next_load_38 w p x e)
    fun _ => run_at 33280 (fun h1 h2 => r801_ptr h1 h2) (by decide) hx ha

/-- Carry load 7: the event is the read of four bytes at the pointer's address. -/
theorem ev_7 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 38, w, p, x⟩ t) (hc : kernel.code[800]? = some ins)
    (hf : Fires 800 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2390 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨800, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2206) hf
    ((reg_x hat (r := 2390) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 8 (instruction 805, `ld.b32 %r1899, [%rd148]`): the successor. -/
theorem nx_8 (hx : x 2250 = sptr g a) (ha : a + 33312 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 39, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 40, w, p,
        valueEx (valueEx x [(2205, v)]) [(2398, sptr g (swzN (a + 33312)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r806_cond (valueOf ⟨.load 39, w, p, valueEx x [(2205, v)]⟩))
    (f := after_load_39 L g ⟨.load 39, w, p, x⟩) (Thread.next_load_39 w p x e)
    fun _ => run_at 33312 (fun h1 h2 => r806_ptr h1 h2) (by decide) hx ha

/-- Carry load 8: the event is the read of four bytes at the pointer's address. -/
theorem ev_8 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 39, w, p, x⟩ t) (hc : kernel.code[805]? = some ins)
    (hf : Fires 805 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2394 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨805, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2205) hf
    ((reg_x hat (r := 2394) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 9 (instruction 810, `ld.b32 %r1898, [%rd152]`): the successor. -/
theorem nx_9 (hx : x 2250 = sptr g a) (ha : a + 37376 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 40, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 41, w, p,
        valueEx (valueEx x [(2204, v)]) [(2402, sptr g (swzN (a + 37376)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r811_cond (valueOf ⟨.load 40, w, p, valueEx x [(2204, v)]⟩))
    (f := after_load_40 L g ⟨.load 40, w, p, x⟩) (Thread.next_load_40 w p x e)
    fun _ => run_at 37376 (fun h1 h2 => r811_ptr h1 h2) (by decide) hx ha

/-- Carry load 9: the event is the read of four bytes at the pointer's address. -/
theorem ev_9 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 40, w, p, x⟩ t) (hc : kernel.code[810]? = some ins)
    (hf : Fires 810 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2398 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨810, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2204) hf
    ((reg_x hat (r := 2398) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 10 (instruction 815, `ld.b32 %r1897, [%rd156]`): the successor. -/
theorem nx_10 (hx : x 2250 = sptr g a) (ha : a + 37408 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 41, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 42, w, p,
        valueEx (valueEx x [(2203, v)]) [(2406, sptr g (swzN (a + 37408)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r816_cond (valueOf ⟨.load 41, w, p, valueEx x [(2203, v)]⟩))
    (f := after_load_41 L g ⟨.load 41, w, p, x⟩) (Thread.next_load_41 w p x e)
    fun _ => run_at 37408 (fun h1 h2 => r816_ptr h1 h2) (by decide) hx ha

/-- Carry load 10: the event is the read of four bytes at the pointer's address. -/
theorem ev_10 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 41, w, p, x⟩ t) (hc : kernel.code[815]? = some ins)
    (hf : Fires 815 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2402 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨815, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2203) hf
    ((reg_x hat (r := 2402) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 11 (instruction 820, `ld.b32 %r1896, [%rd160]`): the successor. -/
theorem nx_11 (hx : x 2250 = sptr g a) (ha : a + 33536 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 42, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 43, w, p,
        valueEx (valueEx x [(2202, v)]) [(2410, sptr g (swzN (a + 33536)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r821_cond (valueOf ⟨.load 42, w, p, valueEx x [(2202, v)]⟩))
    (f := after_load_42 L g ⟨.load 42, w, p, x⟩) (Thread.next_load_42 w p x e)
    fun _ => run_at 33536 (fun h1 h2 => r821_ptr h1 h2) (by decide) hx ha

/-- Carry load 11: the event is the read of four bytes at the pointer's address. -/
theorem ev_11 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 42, w, p, x⟩ t) (hc : kernel.code[820]? = some ins)
    (hf : Fires 820 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2406 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨820, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2202) hf
    ((reg_x hat (r := 2406) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 12 (instruction 825, `ld.b32 %r1895, [%rd164]`): the successor. -/
theorem nx_12 (hx : x 2250 = sptr g a) (ha : a + 33568 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 43, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 44, w, p,
        valueEx (valueEx x [(2201, v)]) [(2414, sptr g (swzN (a + 33568)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r826_cond (valueOf ⟨.load 43, w, p, valueEx x [(2201, v)]⟩))
    (f := after_load_43 L g ⟨.load 43, w, p, x⟩) (Thread.next_load_43 w p x e)
    fun _ => run_at 33568 (fun h1 h2 => r826_ptr h1 h2) (by decide) hx ha

/-- Carry load 12: the event is the read of four bytes at the pointer's address. -/
theorem ev_12 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 43, w, p, x⟩ t) (hc : kernel.code[825]? = some ins)
    (hf : Fires 825 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2410 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨825, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2201) hf
    ((reg_x hat (r := 2410) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 13 (instruction 830, `ld.b32 %r1894, [%rd168]`): the successor. -/
theorem nx_13 (hx : x 2250 = sptr g a) (ha : a + 37632 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 44, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 45, w, p,
        valueEx (valueEx x [(2200, v)]) [(2418, sptr g (swzN (a + 37632)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r831_cond (valueOf ⟨.load 44, w, p, valueEx x [(2200, v)]⟩))
    (f := after_load_44 L g ⟨.load 44, w, p, x⟩) (Thread.next_load_44 w p x e)
    fun _ => run_at 37632 (fun h1 h2 => r831_ptr h1 h2) (by decide) hx ha

/-- Carry load 13: the event is the read of four bytes at the pointer's address. -/
theorem ev_13 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 44, w, p, x⟩ t) (hc : kernel.code[830]? = some ins)
    (hf : Fires 830 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2414 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨830, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2200) hf
    ((reg_x hat (r := 2414) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 14 (instruction 835, `ld.b32 %r1893, [%rd172]`): the successor. -/
theorem nx_14 (hx : x 2250 = sptr g a) (ha : a + 37664 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 45, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 46, w, p,
        valueEx (valueEx x [(2199, v)]) [(2422, sptr g (swzN (a + 37664)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r836_cond (valueOf ⟨.load 45, w, p, valueEx x [(2199, v)]⟩))
    (f := after_load_45 L g ⟨.load 45, w, p, x⟩) (Thread.next_load_45 w p x e)
    fun _ => run_at 37664 (fun h1 h2 => r836_ptr h1 h2) (by decide) hx ha

/-- Carry load 14: the event is the read of four bytes at the pointer's address. -/
theorem ev_14 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 45, w, p, x⟩ t) (hc : kernel.code[835]? = some ins)
    (hf : Fires 835 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2418 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨835, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2199) hf
    ((reg_x hat (r := 2418) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 15 (instruction 840, `ld.b32 %r1892, [%rd176]`): the successor. -/
theorem nx_15 (hx : x 2250 = sptr g a) (ha : a + 40960 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 46, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 47, w, p,
        valueEx (valueEx x [(2198, v)]) [(2426, sptr g (swzN (a + 40960)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r841_cond (valueOf ⟨.load 46, w, p, valueEx x [(2198, v)]⟩))
    (f := after_load_46 L g ⟨.load 46, w, p, x⟩) (Thread.next_load_46 w p x e)
    fun _ => run_at 40960 (fun h1 h2 => r841_ptr h1 h2) (by decide) hx ha

/-- Carry load 15: the event is the read of four bytes at the pointer's address. -/
theorem ev_15 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 46, w, p, x⟩ t) (hc : kernel.code[840]? = some ins)
    (hf : Fires 840 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2422 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨840, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2198) hf
    ((reg_x hat (r := 2422) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 16 (instruction 845, `ld.b32 %r1891, [%rd180]`): the successor. -/
theorem nx_16 (hx : x 2250 = sptr g a) (ha : a + 40992 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 47, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 48, w, p,
        valueEx (valueEx x [(2197, v)]) [(2430, sptr g (swzN (a + 40992)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r846_cond (valueOf ⟨.load 47, w, p, valueEx x [(2197, v)]⟩))
    (f := after_load_47 L g ⟨.load 47, w, p, x⟩) (Thread.next_load_47 w p x e)
    fun _ => run_at 40992 (fun h1 h2 => r846_ptr h1 h2) (by decide) hx ha

/-- Carry load 16: the event is the read of four bytes at the pointer's address. -/
theorem ev_16 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 47, w, p, x⟩ t) (hc : kernel.code[845]? = some ins)
    (hf : Fires 845 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2426 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨845, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2197) hf
    ((reg_x hat (r := 2426) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 17 (instruction 850, `ld.b32 %r1890, [%rd184]`): the successor. -/
theorem nx_17 (hx : x 2250 = sptr g a) (ha : a + 45056 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 48, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 49, w, p,
        valueEx (valueEx x [(2196, v)]) [(2434, sptr g (swzN (a + 45056)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r851_cond (valueOf ⟨.load 48, w, p, valueEx x [(2196, v)]⟩))
    (f := after_load_48 L g ⟨.load 48, w, p, x⟩) (Thread.next_load_48 w p x e)
    fun _ => run_at 45056 (fun h1 h2 => r851_ptr h1 h2) (by decide) hx ha

/-- Carry load 17: the event is the read of four bytes at the pointer's address. -/
theorem ev_17 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 48, w, p, x⟩ t) (hc : kernel.code[850]? = some ins)
    (hf : Fires 850 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2430 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨850, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2196) hf
    ((reg_x hat (r := 2430) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 18 (instruction 855, `ld.b32 %r1889, [%rd188]`): the successor. -/
theorem nx_18 (hx : x 2250 = sptr g a) (ha : a + 45088 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 49, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 50, w, p,
        valueEx (valueEx x [(2195, v)]) [(2438, sptr g (swzN (a + 45088)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r856_cond (valueOf ⟨.load 49, w, p, valueEx x [(2195, v)]⟩))
    (f := after_load_49 L g ⟨.load 49, w, p, x⟩) (Thread.next_load_49 w p x e)
    fun _ => run_at 45088 (fun h1 h2 => r856_ptr h1 h2) (by decide) hx ha

/-- Carry load 18: the event is the read of four bytes at the pointer's address. -/
theorem ev_18 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 49, w, p, x⟩ t) (hc : kernel.code[855]? = some ins)
    (hf : Fires 855 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2434 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨855, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2195) hf
    ((reg_x hat (r := 2434) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 19 (instruction 860, `ld.b32 %r1888, [%rd192]`): the successor. -/
theorem nx_19 (hx : x 2250 = sptr g a) (ha : a + 41216 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 50, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 51, w, p,
        valueEx (valueEx x [(2194, v)]) [(2442, sptr g (swzN (a + 41216)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r861_cond (valueOf ⟨.load 50, w, p, valueEx x [(2194, v)]⟩))
    (f := after_load_50 L g ⟨.load 50, w, p, x⟩) (Thread.next_load_50 w p x e)
    fun _ => run_at 41216 (fun h1 h2 => r861_ptr h1 h2) (by decide) hx ha

/-- Carry load 19: the event is the read of four bytes at the pointer's address. -/
theorem ev_19 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 50, w, p, x⟩ t) (hc : kernel.code[860]? = some ins)
    (hf : Fires 860 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2438 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨860, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2194) hf
    ((reg_x hat (r := 2438) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 20 (instruction 865, `ld.b32 %r1887, [%rd196]`): the successor. -/
theorem nx_20 (hx : x 2250 = sptr g a) (ha : a + 41248 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 51, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 52, w, p,
        valueEx (valueEx x [(2193, v)]) [(2446, sptr g (swzN (a + 41248)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r866_cond (valueOf ⟨.load 51, w, p, valueEx x [(2193, v)]⟩))
    (f := after_load_51 L g ⟨.load 51, w, p, x⟩) (Thread.next_load_51 w p x e)
    fun _ => run_at 41248 (fun h1 h2 => r866_ptr h1 h2) (by decide) hx ha

/-- Carry load 20: the event is the read of four bytes at the pointer's address. -/
theorem ev_20 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 51, w, p, x⟩ t) (hc : kernel.code[865]? = some ins)
    (hf : Fires 865 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2442 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨865, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2193) hf
    ((reg_x hat (r := 2442) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 21 (instruction 870, `ld.b32 %r1886, [%rd200]`): the successor. -/
theorem nx_21 (hx : x 2250 = sptr g a) (ha : a + 45312 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 52, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 53, w, p,
        valueEx (valueEx x [(2192, v)]) [(2450, sptr g (swzN (a + 45312)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r871_cond (valueOf ⟨.load 52, w, p, valueEx x [(2192, v)]⟩))
    (f := after_load_52 L g ⟨.load 52, w, p, x⟩) (Thread.next_load_52 w p x e)
    fun _ => run_at 45312 (fun h1 h2 => r871_ptr h1 h2) (by decide) hx ha

/-- Carry load 21: the event is the read of four bytes at the pointer's address. -/
theorem ev_21 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 52, w, p, x⟩ t) (hc : kernel.code[870]? = some ins)
    (hf : Fires 870 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2446 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨870, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2192) hf
    ((reg_x hat (r := 2446) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 22 (instruction 875, `ld.b32 %r1885, [%rd204]`): the successor. -/
theorem nx_22 (hx : x 2250 = sptr g a) (ha : a + 45344 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 53, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 54, w, p,
        valueEx (valueEx x [(2191, v)]) [(2454, sptr g (swzN (a + 45344)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r876_cond (valueOf ⟨.load 53, w, p, valueEx x [(2191, v)]⟩))
    (f := after_load_53 L g ⟨.load 53, w, p, x⟩) (Thread.next_load_53 w p x e)
    fun _ => run_at 45344 (fun h1 h2 => r876_ptr h1 h2) (by decide) hx ha

/-- Carry load 22: the event is the read of four bytes at the pointer's address. -/
theorem ev_22 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 53, w, p, x⟩ t) (hc : kernel.code[875]? = some ins)
    (hf : Fires 875 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2450 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨875, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2191) hf
    ((reg_x hat (r := 2450) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 23 (instruction 880, `ld.b32 %r1884, [%rd208]`): the successor. -/
theorem nx_23 (hx : x 2250 = sptr g a) (ha : a + 41472 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 54, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 55, w, p,
        valueEx (valueEx x [(2190, v)]) [(2458, sptr g (swzN (a + 41472)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r881_cond (valueOf ⟨.load 54, w, p, valueEx x [(2190, v)]⟩))
    (f := after_load_54 L g ⟨.load 54, w, p, x⟩) (Thread.next_load_54 w p x e)
    fun _ => run_at 41472 (fun h1 h2 => r881_ptr h1 h2) (by decide) hx ha

/-- Carry load 23: the event is the read of four bytes at the pointer's address. -/
theorem ev_23 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 54, w, p, x⟩ t) (hc : kernel.code[880]? = some ins)
    (hf : Fires 880 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2454 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨880, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2190) hf
    ((reg_x hat (r := 2454) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 24 (instruction 885, `ld.b32 %r1883, [%rd212]`): the successor. -/
theorem nx_24 (hx : x 2250 = sptr g a) (ha : a + 41504 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 55, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 56, w, p,
        valueEx (valueEx x [(2189, v)]) [(2462, sptr g (swzN (a + 41504)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r886_cond (valueOf ⟨.load 55, w, p, valueEx x [(2189, v)]⟩))
    (f := after_load_55 L g ⟨.load 55, w, p, x⟩) (Thread.next_load_55 w p x e)
    fun _ => run_at 41504 (fun h1 h2 => r886_ptr h1 h2) (by decide) hx ha

/-- Carry load 24: the event is the read of four bytes at the pointer's address. -/
theorem ev_24 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 55, w, p, x⟩ t) (hc : kernel.code[885]? = some ins)
    (hf : Fires 885 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2458 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨885, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2189) hf
    ((reg_x hat (r := 2458) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 25 (instruction 890, `ld.b32 %r1882, [%rd216]`): the successor. -/
theorem nx_25 (hx : x 2250 = sptr g a) (ha : a + 45568 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 56, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 57, w, p,
        valueEx (valueEx x [(2188, v)]) [(2466, sptr g (swzN (a + 45568)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r891_cond (valueOf ⟨.load 56, w, p, valueEx x [(2188, v)]⟩))
    (f := after_load_56 L g ⟨.load 56, w, p, x⟩) (Thread.next_load_56 w p x e)
    fun _ => run_at 45568 (fun h1 h2 => r891_ptr h1 h2) (by decide) hx ha

/-- Carry load 25: the event is the read of four bytes at the pointer's address. -/
theorem ev_25 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 56, w, p, x⟩ t) (hc : kernel.code[890]? = some ins)
    (hf : Fires 890 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2462 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨890, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2188) hf
    ((reg_x hat (r := 2462) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 26 (instruction 895, `ld.b32 %r1881, [%rd220]`): the successor. -/
theorem nx_26 (hx : x 2250 = sptr g a) (ha : a + 45600 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 57, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 58, w, p,
        valueEx (valueEx x [(2187, v)]) [(2470, sptr g (swzN (a + 45600)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r896_cond (valueOf ⟨.load 57, w, p, valueEx x [(2187, v)]⟩))
    (f := after_load_57 L g ⟨.load 57, w, p, x⟩) (Thread.next_load_57 w p x e)
    fun _ => run_at 45600 (fun h1 h2 => r896_ptr h1 h2) (by decide) hx ha

/-- Carry load 26: the event is the read of four bytes at the pointer's address. -/
theorem ev_26 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 57, w, p, x⟩ t) (hc : kernel.code[895]? = some ins)
    (hf : Fires 895 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2466 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨895, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2187) hf
    ((reg_x hat (r := 2466) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 27 (instruction 900, `ld.b32 %r1880, [%rd224]`): the successor. -/
theorem nx_27 (hx : x 2250 = sptr g a) (ha : a + 41728 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 58, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 59, w, p,
        valueEx (valueEx x [(2186, v)]) [(2474, sptr g (swzN (a + 41728)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r901_cond (valueOf ⟨.load 58, w, p, valueEx x [(2186, v)]⟩))
    (f := after_load_58 L g ⟨.load 58, w, p, x⟩) (Thread.next_load_58 w p x e)
    fun _ => run_at 41728 (fun h1 h2 => r901_ptr h1 h2) (by decide) hx ha

/-- Carry load 27: the event is the read of four bytes at the pointer's address. -/
theorem ev_27 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 58, w, p, x⟩ t) (hc : kernel.code[900]? = some ins)
    (hf : Fires 900 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2470 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨900, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2186) hf
    ((reg_x hat (r := 2470) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 28 (instruction 905, `ld.b32 %r1879, [%rd228]`): the successor. -/
theorem nx_28 (hx : x 2250 = sptr g a) (ha : a + 41760 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 59, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 60, w, p,
        valueEx (valueEx x [(2185, v)]) [(2478, sptr g (swzN (a + 41760)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r906_cond (valueOf ⟨.load 59, w, p, valueEx x [(2185, v)]⟩))
    (f := after_load_59 L g ⟨.load 59, w, p, x⟩) (Thread.next_load_59 w p x e)
    fun _ => run_at 41760 (fun h1 h2 => r906_ptr h1 h2) (by decide) hx ha

/-- Carry load 28: the event is the read of four bytes at the pointer's address. -/
theorem ev_28 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 59, w, p, x⟩ t) (hc : kernel.code[905]? = some ins)
    (hf : Fires 905 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2474 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨905, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2185) hf
    ((reg_x hat (r := 2474) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 29 (instruction 910, `ld.b32 %r1878, [%rd232]`): the successor. -/
theorem nx_29 (hx : x 2250 = sptr g a) (ha : a + 45824 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 60, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 61, w, p,
        valueEx (valueEx x [(2184, v)]) [(2482, sptr g (swzN (a + 45824)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r911_cond (valueOf ⟨.load 60, w, p, valueEx x [(2184, v)]⟩))
    (f := after_load_60 L g ⟨.load 60, w, p, x⟩) (Thread.next_load_60 w p x e)
    fun _ => run_at 45824 (fun h1 h2 => r911_ptr h1 h2) (by decide) hx ha

/-- Carry load 29: the event is the read of four bytes at the pointer's address. -/
theorem ev_29 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 60, w, p, x⟩ t) (hc : kernel.code[910]? = some ins)
    (hf : Fires 910 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2478 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨910, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2184) hf
    ((reg_x hat (r := 2478) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 30 (instruction 915, `ld.b32 %r1877, [%rd236]`): the successor. -/
theorem nx_30 (hx : x 2250 = sptr g a) (ha : a + 45856 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 61, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 62, w, p,
        valueEx (valueEx x [(2183, v)]) [(2486, sptr g (swzN (a + 45856)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r916_cond (valueOf ⟨.load 61, w, p, valueEx x [(2183, v)]⟩))
    (f := after_load_61 L g ⟨.load 61, w, p, x⟩) (Thread.next_load_61 w p x e)
    fun _ => run_at 45856 (fun h1 h2 => r916_ptr h1 h2) (by decide) hx ha

/-- Carry load 30: the event is the read of four bytes at the pointer's address. -/
theorem ev_30 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 61, w, p, x⟩ t) (hc : kernel.code[915]? = some ins)
    (hf : Fires 915 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2482 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨915, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2183) hf
    ((reg_x hat (r := 2482) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 31 (instruction 920, `ld.b32 %r1876, [%rd240]`): the successor. -/
theorem nx_31 (hx : x 2250 = sptr g a) (ha : a + 49152 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 62, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 63, w, p,
        valueEx (valueEx x [(2182, v)]) [(2490, sptr g (swzN (a + 49152)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r921_cond (valueOf ⟨.load 62, w, p, valueEx x [(2182, v)]⟩))
    (f := after_load_62 L g ⟨.load 62, w, p, x⟩) (Thread.next_load_62 w p x e)
    fun _ => run_at 49152 (fun h1 h2 => r921_ptr h1 h2) (by decide) hx ha

/-- Carry load 31: the event is the read of four bytes at the pointer's address. -/
theorem ev_31 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 62, w, p, x⟩ t) (hc : kernel.code[920]? = some ins)
    (hf : Fires 920 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2486 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨920, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2182) hf
    ((reg_x hat (r := 2486) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 32 (instruction 925, `ld.b32 %r1875, [%rd244]`): the successor. -/
theorem nx_32 (hx : x 2250 = sptr g a) (ha : a + 49184 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 63, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 64, w, p,
        valueEx (valueEx x [(2181, v)]) [(2494, sptr g (swzN (a + 49184)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r926_cond (valueOf ⟨.load 63, w, p, valueEx x [(2181, v)]⟩))
    (f := after_load_63 L g ⟨.load 63, w, p, x⟩) (Thread.next_load_63 w p x e)
    fun _ => run_at 49184 (fun h1 h2 => r926_ptr h1 h2) (by decide) hx ha

/-- Carry load 32: the event is the read of four bytes at the pointer's address. -/
theorem ev_32 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 63, w, p, x⟩ t) (hc : kernel.code[925]? = some ins)
    (hf : Fires 925 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2490 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨925, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2181) hf
    ((reg_x hat (r := 2490) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 33 (instruction 930, `ld.b32 %r1874, [%rd248]`): the successor. -/
theorem nx_33 (hx : x 2250 = sptr g a) (ha : a + 53248 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 64, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 65, w, p,
        valueEx (valueEx x [(2180, v)]) [(2498, sptr g (swzN (a + 53248)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r931_cond (valueOf ⟨.load 64, w, p, valueEx x [(2180, v)]⟩))
    (f := after_load_64 L g ⟨.load 64, w, p, x⟩) (Thread.next_load_64 w p x e)
    fun _ => run_at 53248 (fun h1 h2 => r931_ptr h1 h2) (by decide) hx ha

/-- Carry load 33: the event is the read of four bytes at the pointer's address. -/
theorem ev_33 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 64, w, p, x⟩ t) (hc : kernel.code[930]? = some ins)
    (hf : Fires 930 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2494 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨930, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2180) hf
    ((reg_x hat (r := 2494) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 34 (instruction 935, `ld.b32 %r1873, [%rd252]`): the successor. -/
theorem nx_34 (hx : x 2250 = sptr g a) (ha : a + 53280 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 65, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 66, w, p,
        valueEx (valueEx x [(2179, v)]) [(2502, sptr g (swzN (a + 53280)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r936_cond (valueOf ⟨.load 65, w, p, valueEx x [(2179, v)]⟩))
    (f := after_load_65 L g ⟨.load 65, w, p, x⟩) (Thread.next_load_65 w p x e)
    fun _ => run_at 53280 (fun h1 h2 => r936_ptr h1 h2) (by decide) hx ha

/-- Carry load 34: the event is the read of four bytes at the pointer's address. -/
theorem ev_34 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 65, w, p, x⟩ t) (hc : kernel.code[935]? = some ins)
    (hf : Fires 935 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2498 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨935, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2179) hf
    ((reg_x hat (r := 2498) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 35 (instruction 940, `ld.b32 %r1872, [%rd256]`): the successor. -/
theorem nx_35 (hx : x 2250 = sptr g a) (ha : a + 49408 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 66, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 67, w, p,
        valueEx (valueEx x [(2178, v)]) [(2506, sptr g (swzN (a + 49408)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r941_cond (valueOf ⟨.load 66, w, p, valueEx x [(2178, v)]⟩))
    (f := after_load_66 L g ⟨.load 66, w, p, x⟩) (Thread.next_load_66 w p x e)
    fun _ => run_at 49408 (fun h1 h2 => r941_ptr h1 h2) (by decide) hx ha

/-- Carry load 35: the event is the read of four bytes at the pointer's address. -/
theorem ev_35 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 66, w, p, x⟩ t) (hc : kernel.code[940]? = some ins)
    (hf : Fires 940 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2502 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨940, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2178) hf
    ((reg_x hat (r := 2502) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 36 (instruction 945, `ld.b32 %r1871, [%rd260]`): the successor. -/
theorem nx_36 (hx : x 2250 = sptr g a) (ha : a + 49440 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 67, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 68, w, p,
        valueEx (valueEx x [(2177, v)]) [(2510, sptr g (swzN (a + 49440)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r946_cond (valueOf ⟨.load 67, w, p, valueEx x [(2177, v)]⟩))
    (f := after_load_67 L g ⟨.load 67, w, p, x⟩) (Thread.next_load_67 w p x e)
    fun _ => run_at 49440 (fun h1 h2 => r946_ptr h1 h2) (by decide) hx ha

/-- Carry load 36: the event is the read of four bytes at the pointer's address. -/
theorem ev_36 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 67, w, p, x⟩ t) (hc : kernel.code[945]? = some ins)
    (hf : Fires 945 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2506 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨945, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2177) hf
    ((reg_x hat (r := 2506) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 37 (instruction 950, `ld.b32 %r1870, [%rd264]`): the successor. -/
theorem nx_37 (hx : x 2250 = sptr g a) (ha : a + 53504 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 68, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 69, w, p,
        valueEx (valueEx x [(2176, v)]) [(2514, sptr g (swzN (a + 53504)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r951_cond (valueOf ⟨.load 68, w, p, valueEx x [(2176, v)]⟩))
    (f := after_load_68 L g ⟨.load 68, w, p, x⟩) (Thread.next_load_68 w p x e)
    fun _ => run_at 53504 (fun h1 h2 => r951_ptr h1 h2) (by decide) hx ha

/-- Carry load 37: the event is the read of four bytes at the pointer's address. -/
theorem ev_37 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 68, w, p, x⟩ t) (hc : kernel.code[950]? = some ins)
    (hf : Fires 950 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2510 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨950, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2176) hf
    ((reg_x hat (r := 2510) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 38 (instruction 955, `ld.b32 %r1869, [%rd268]`): the successor. -/
theorem nx_38 (hx : x 2250 = sptr g a) (ha : a + 53536 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 69, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 70, w, p,
        valueEx (valueEx x [(2175, v)]) [(2518, sptr g (swzN (a + 53536)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r956_cond (valueOf ⟨.load 69, w, p, valueEx x [(2175, v)]⟩))
    (f := after_load_69 L g ⟨.load 69, w, p, x⟩) (Thread.next_load_69 w p x e)
    fun _ => run_at 53536 (fun h1 h2 => r956_ptr h1 h2) (by decide) hx ha

/-- Carry load 38: the event is the read of four bytes at the pointer's address. -/
theorem ev_38 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 69, w, p, x⟩ t) (hc : kernel.code[955]? = some ins)
    (hf : Fires 955 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2514 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨955, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2175) hf
    ((reg_x hat (r := 2514) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 39 (instruction 960, `ld.b32 %r1868, [%rd272]`): the successor. -/
theorem nx_39 (hx : x 2250 = sptr g a) (ha : a + 49664 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 70, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 71, w, p,
        valueEx (valueEx x [(2174, v)]) [(2522, sptr g (swzN (a + 49664)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r961_cond (valueOf ⟨.load 70, w, p, valueEx x [(2174, v)]⟩))
    (f := after_load_70 L g ⟨.load 70, w, p, x⟩) (Thread.next_load_70 w p x e)
    fun _ => run_at 49664 (fun h1 h2 => r961_ptr h1 h2) (by decide) hx ha

/-- Carry load 39: the event is the read of four bytes at the pointer's address. -/
theorem ev_39 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 70, w, p, x⟩ t) (hc : kernel.code[960]? = some ins)
    (hf : Fires 960 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2518 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨960, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2174) hf
    ((reg_x hat (r := 2518) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 40 (instruction 965, `ld.b32 %r1867, [%rd276]`): the successor. -/
theorem nx_40 (hx : x 2250 = sptr g a) (ha : a + 49696 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 71, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 72, w, p,
        valueEx (valueEx x [(2173, v)]) [(2526, sptr g (swzN (a + 49696)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r966_cond (valueOf ⟨.load 71, w, p, valueEx x [(2173, v)]⟩))
    (f := after_load_71 L g ⟨.load 71, w, p, x⟩) (Thread.next_load_71 w p x e)
    fun _ => run_at 49696 (fun h1 h2 => r966_ptr h1 h2) (by decide) hx ha

/-- Carry load 40: the event is the read of four bytes at the pointer's address. -/
theorem ev_40 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 71, w, p, x⟩ t) (hc : kernel.code[965]? = some ins)
    (hf : Fires 965 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2522 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨965, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2173) hf
    ((reg_x hat (r := 2522) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 41 (instruction 970, `ld.b32 %r1866, [%rd280]`): the successor. -/
theorem nx_41 (hx : x 2250 = sptr g a) (ha : a + 53760 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 72, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 73, w, p,
        valueEx (valueEx x [(2172, v)]) [(2530, sptr g (swzN (a + 53760)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r971_cond (valueOf ⟨.load 72, w, p, valueEx x [(2172, v)]⟩))
    (f := after_load_72 L g ⟨.load 72, w, p, x⟩) (Thread.next_load_72 w p x e)
    fun _ => run_at 53760 (fun h1 h2 => r971_ptr h1 h2) (by decide) hx ha

/-- Carry load 41: the event is the read of four bytes at the pointer's address. -/
theorem ev_41 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 72, w, p, x⟩ t) (hc : kernel.code[970]? = some ins)
    (hf : Fires 970 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2526 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨970, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2172) hf
    ((reg_x hat (r := 2526) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 42 (instruction 975, `ld.b32 %r1865, [%rd284]`): the successor. -/
theorem nx_42 (hx : x 2250 = sptr g a) (ha : a + 53792 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 73, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 74, w, p,
        valueEx (valueEx x [(2171, v)]) [(2534, sptr g (swzN (a + 53792)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r976_cond (valueOf ⟨.load 73, w, p, valueEx x [(2171, v)]⟩))
    (f := after_load_73 L g ⟨.load 73, w, p, x⟩) (Thread.next_load_73 w p x e)
    fun _ => run_at 53792 (fun h1 h2 => r976_ptr h1 h2) (by decide) hx ha

/-- Carry load 42: the event is the read of four bytes at the pointer's address. -/
theorem ev_42 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 73, w, p, x⟩ t) (hc : kernel.code[975]? = some ins)
    (hf : Fires 975 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2530 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨975, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2171) hf
    ((reg_x hat (r := 2530) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 43 (instruction 980, `ld.b32 %r1864, [%rd288]`): the successor. -/
theorem nx_43 (hx : x 2250 = sptr g a) (ha : a + 49920 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 74, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 75, w, p,
        valueEx (valueEx x [(2170, v)]) [(2538, sptr g (swzN (a + 49920)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r981_cond (valueOf ⟨.load 74, w, p, valueEx x [(2170, v)]⟩))
    (f := after_load_74 L g ⟨.load 74, w, p, x⟩) (Thread.next_load_74 w p x e)
    fun _ => run_at 49920 (fun h1 h2 => r981_ptr h1 h2) (by decide) hx ha

/-- Carry load 43: the event is the read of four bytes at the pointer's address. -/
theorem ev_43 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 74, w, p, x⟩ t) (hc : kernel.code[980]? = some ins)
    (hf : Fires 980 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2534 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨980, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2170) hf
    ((reg_x hat (r := 2534) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 44 (instruction 985, `ld.b32 %r1863, [%rd292]`): the successor. -/
theorem nx_44 (hx : x 2250 = sptr g a) (ha : a + 49952 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 75, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 76, w, p,
        valueEx (valueEx x [(2169, v)]) [(2542, sptr g (swzN (a + 49952)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r986_cond (valueOf ⟨.load 75, w, p, valueEx x [(2169, v)]⟩))
    (f := after_load_75 L g ⟨.load 75, w, p, x⟩) (Thread.next_load_75 w p x e)
    fun _ => run_at 49952 (fun h1 h2 => r986_ptr h1 h2) (by decide) hx ha

/-- Carry load 44: the event is the read of four bytes at the pointer's address. -/
theorem ev_44 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 75, w, p, x⟩ t) (hc : kernel.code[985]? = some ins)
    (hf : Fires 985 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2538 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨985, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2169) hf
    ((reg_x hat (r := 2538) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 45 (instruction 990, `ld.b32 %r1862, [%rd296]`): the successor. -/
theorem nx_45 (hx : x 2250 = sptr g a) (ha : a + 54016 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 76, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 77, w, p,
        valueEx (valueEx x [(2168, v)]) [(2546, sptr g (swzN (a + 54016)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r991_cond (valueOf ⟨.load 76, w, p, valueEx x [(2168, v)]⟩))
    (f := after_load_76 L g ⟨.load 76, w, p, x⟩) (Thread.next_load_76 w p x e)
    fun _ => run_at 54016 (fun h1 h2 => r991_ptr h1 h2) (by decide) hx ha

/-- Carry load 45: the event is the read of four bytes at the pointer's address. -/
theorem ev_45 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 76, w, p, x⟩ t) (hc : kernel.code[990]? = some ins)
    (hf : Fires 990 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2542 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨990, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2168) hf
    ((reg_x hat (r := 2542) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 46 (instruction 995, `ld.b32 %r1861, [%rd300]`): the successor. -/
theorem nx_46 (hx : x 2250 = sptr g a) (ha : a + 54048 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 77, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 78, w, p,
        valueEx (valueEx x [(2167, v)]) [(2550, sptr g (swzN (a + 54048)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r996_cond (valueOf ⟨.load 77, w, p, valueEx x [(2167, v)]⟩))
    (f := after_load_77 L g ⟨.load 77, w, p, x⟩) (Thread.next_load_77 w p x e)
    fun _ => run_at 54048 (fun h1 h2 => r996_ptr h1 h2) (by decide) hx ha

/-- Carry load 46: the event is the read of four bytes at the pointer's address. -/
theorem ev_46 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 77, w, p, x⟩ t) (hc : kernel.code[995]? = some ins)
    (hf : Fires 995 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2546 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨995, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2167) hf
    ((reg_x hat (r := 2546) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 47 (instruction 1000, `ld.b32 %r1860, [%rd304]`): the successor. -/
theorem nx_47 (hx : x 2250 = sptr g a) (ha : a + 57344 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 78, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 79, w, p,
        valueEx (valueEx x [(2166, v)]) [(2554, sptr g (swzN (a + 57344)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1001_cond (valueOf ⟨.load 78, w, p, valueEx x [(2166, v)]⟩))
    (f := after_load_78 L g ⟨.load 78, w, p, x⟩) (Thread.next_load_78 w p x e)
    fun _ => run_at 57344 (fun h1 h2 => r1001_ptr h1 h2) (by decide) hx ha

/-- Carry load 47: the event is the read of four bytes at the pointer's address. -/
theorem ev_47 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 78, w, p, x⟩ t) (hc : kernel.code[1000]? = some ins)
    (hf : Fires 1000 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2550 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1000, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2166) hf
    ((reg_x hat (r := 2550) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 48 (instruction 1005, `ld.b32 %r1859, [%rd308]`): the successor. -/
theorem nx_48 (hx : x 2250 = sptr g a) (ha : a + 57376 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 79, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 80, w, p,
        valueEx (valueEx x [(2165, v)]) [(2558, sptr g (swzN (a + 57376)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1006_cond (valueOf ⟨.load 79, w, p, valueEx x [(2165, v)]⟩))
    (f := after_load_79 L g ⟨.load 79, w, p, x⟩) (Thread.next_load_79 w p x e)
    fun _ => run_at 57376 (fun h1 h2 => r1006_ptr h1 h2) (by decide) hx ha

/-- Carry load 48: the event is the read of four bytes at the pointer's address. -/
theorem ev_48 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 79, w, p, x⟩ t) (hc : kernel.code[1005]? = some ins)
    (hf : Fires 1005 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2554 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1005, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2165) hf
    ((reg_x hat (r := 2554) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 49 (instruction 1010, `ld.b32 %r1858, [%rd312]`): the successor. -/
theorem nx_49 (hx : x 2250 = sptr g a) (ha : a + 61440 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 80, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 81, w, p,
        valueEx (valueEx x [(2164, v)]) [(2562, sptr g (swzN (a + 61440)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1011_cond (valueOf ⟨.load 80, w, p, valueEx x [(2164, v)]⟩))
    (f := after_load_80 L g ⟨.load 80, w, p, x⟩) (Thread.next_load_80 w p x e)
    fun _ => run_at 61440 (fun h1 h2 => r1011_ptr h1 h2) (by decide) hx ha

/-- Carry load 49: the event is the read of four bytes at the pointer's address. -/
theorem ev_49 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 80, w, p, x⟩ t) (hc : kernel.code[1010]? = some ins)
    (hf : Fires 1010 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2558 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1010, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_generic_59)
  exact ev_gld hpre hg (d := 2164) hf
    ((reg_x hat (r := 2558) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 50 (instruction 1015, `ld.b32 %r1857, [%rd316]`): the successor. -/
theorem nx_50 (hx : x 2250 = sptr g a) (ha : a + 61472 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 81, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 82, w, p,
        valueEx (valueEx x [(2163, v)]) [(2566, sptr g (swzN (a + 61472)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1016_cond (valueOf ⟨.load 81, w, p, valueEx x [(2163, v)]⟩))
    (f := after_load_81 L g ⟨.load 81, w, p, x⟩) (Thread.next_load_81 w p x e)
    fun _ => run_at 61472 (fun h1 h2 => r1016_ptr h1 h2) (by decide) hx ha

/-- Carry load 50: the event is the read of four bytes at the pointer's address. -/
theorem ev_50 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 81, w, p, x⟩ t) (hc : kernel.code[1015]? = some ins)
    (hf : Fires 1015 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2562 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1015, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_generic_60)
  exact ev_gld hpre hg (d := 2163) hf
    ((reg_x hat (r := 2562) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 51 (instruction 1020, `ld.b32 %r1856, [%rd320]`): the successor. -/
theorem nx_51 (hx : x 2250 = sptr g a) (ha : a + 57600 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 82, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 83, w, p,
        valueEx (valueEx x [(2162, v)]) [(2570, sptr g (swzN (a + 57600)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1021_cond (valueOf ⟨.load 82, w, p, valueEx x [(2162, v)]⟩))
    (f := after_load_82 L g ⟨.load 82, w, p, x⟩) (Thread.next_load_82 w p x e)
    fun _ => run_at 57600 (fun h1 h2 => r1021_ptr h1 h2) (by decide) hx ha

/-- Carry load 51: the event is the read of four bytes at the pointer's address. -/
theorem ev_51 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 82, w, p, x⟩ t) (hc : kernel.code[1020]? = some ins)
    (hf : Fires 1020 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2566 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1020, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_generic_61)
  exact ev_gld hpre hg (d := 2162) hf
    ((reg_x hat (r := 2566) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 52 (instruction 1025, `ld.b32 %r1855, [%rd324]`): the successor. -/
theorem nx_52 (hx : x 2250 = sptr g a) (ha : a + 57632 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 83, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 84, w, p,
        valueEx (valueEx x [(2161, v)]) [(2574, sptr g (swzN (a + 57632)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1026_cond (valueOf ⟨.load 83, w, p, valueEx x [(2161, v)]⟩))
    (f := after_load_83 L g ⟨.load 83, w, p, x⟩) (Thread.next_load_83 w p x e)
    fun _ => run_at 57632 (fun h1 h2 => r1026_ptr h1 h2) (by decide) hx ha

/-- Carry load 52: the event is the read of four bytes at the pointer's address. -/
theorem ev_52 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 83, w, p, x⟩ t) (hc : kernel.code[1025]? = some ins)
    (hf : Fires 1025 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2570 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1025, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2161) hf
    ((reg_x hat (r := 2570) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 53 (instruction 1030, `ld.b32 %r1854, [%rd328]`): the successor. -/
theorem nx_53 (hx : x 2250 = sptr g a) (ha : a + 61696 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 84, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 85, w, p,
        valueEx (valueEx x [(2160, v)]) [(2578, sptr g (swzN (a + 61696)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1031_cond (valueOf ⟨.load 84, w, p, valueEx x [(2160, v)]⟩))
    (f := after_load_84 L g ⟨.load 84, w, p, x⟩) (Thread.next_load_84 w p x e)
    fun _ => run_at 61696 (fun h1 h2 => r1031_ptr h1 h2) (by decide) hx ha

/-- Carry load 53: the event is the read of four bytes at the pointer's address. -/
theorem ev_53 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 84, w, p, x⟩ t) (hc : kernel.code[1030]? = some ins)
    (hf : Fires 1030 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2574 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1030, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2160) hf
    ((reg_x hat (r := 2574) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 54 (instruction 1035, `ld.b32 %r1853, [%rd332]`): the successor. -/
theorem nx_54 (hx : x 2250 = sptr g a) (ha : a + 61728 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 85, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 86, w, p,
        valueEx (valueEx x [(2159, v)]) [(2582, sptr g (swzN (a + 61728)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1036_cond (valueOf ⟨.load 85, w, p, valueEx x [(2159, v)]⟩))
    (f := after_load_85 L g ⟨.load 85, w, p, x⟩) (Thread.next_load_85 w p x e)
    fun _ => run_at 61728 (fun h1 h2 => r1036_ptr h1 h2) (by decide) hx ha

/-- Carry load 54: the event is the read of four bytes at the pointer's address. -/
theorem ev_54 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 85, w, p, x⟩ t) (hc : kernel.code[1035]? = some ins)
    (hf : Fires 1035 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2578 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1035, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2159) hf
    ((reg_x hat (r := 2578) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 55 (instruction 1040, `ld.b32 %r1852, [%rd336]`): the successor. -/
theorem nx_55 (hx : x 2250 = sptr g a) (ha : a + 57856 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 86, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 87, w, p,
        valueEx (valueEx x [(2158, v)]) [(2586, sptr g (swzN (a + 57856)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1041_cond (valueOf ⟨.load 86, w, p, valueEx x [(2158, v)]⟩))
    (f := after_load_86 L g ⟨.load 86, w, p, x⟩) (Thread.next_load_86 w p x e)
    fun _ => run_at 57856 (fun h1 h2 => r1041_ptr h1 h2) (by decide) hx ha

/-- Carry load 55: the event is the read of four bytes at the pointer's address. -/
theorem ev_55 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 86, w, p, x⟩ t) (hc : kernel.code[1040]? = some ins)
    (hf : Fires 1040 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2582 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1040, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2158) hf
    ((reg_x hat (r := 2582) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 56 (instruction 1045, `ld.b32 %r1851, [%rd340]`): the successor. -/
theorem nx_56 (hx : x 2250 = sptr g a) (ha : a + 57888 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 87, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 88, w, p,
        valueEx (valueEx x [(2157, v)]) [(2590, sptr g (swzN (a + 57888)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1046_cond (valueOf ⟨.load 87, w, p, valueEx x [(2157, v)]⟩))
    (f := after_load_87 L g ⟨.load 87, w, p, x⟩) (Thread.next_load_87 w p x e)
    fun _ => run_at 57888 (fun h1 h2 => r1046_ptr h1 h2) (by decide) hx ha

/-- Carry load 56: the event is the read of four bytes at the pointer's address. -/
theorem ev_56 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 87, w, p, x⟩ t) (hc : kernel.code[1045]? = some ins)
    (hf : Fires 1045 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2586 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1045, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2157) hf
    ((reg_x hat (r := 2586) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 57 (instruction 1050, `ld.b32 %r1850, [%rd344]`): the successor. -/
theorem nx_57 (hx : x 2250 = sptr g a) (ha : a + 61952 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 88, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 89, w, p,
        valueEx (valueEx x [(2156, v)]) [(2594, sptr g (swzN (a + 61952)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1051_cond (valueOf ⟨.load 88, w, p, valueEx x [(2156, v)]⟩))
    (f := after_load_88 L g ⟨.load 88, w, p, x⟩) (Thread.next_load_88 w p x e)
    fun _ => run_at 61952 (fun h1 h2 => r1051_ptr h1 h2) (by decide) hx ha

/-- Carry load 57: the event is the read of four bytes at the pointer's address. -/
theorem ev_57 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 88, w, p, x⟩ t) (hc : kernel.code[1050]? = some ins)
    (hf : Fires 1050 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2590 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1050, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2156) hf
    ((reg_x hat (r := 2590) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 58 (instruction 1055, `ld.b32 %r1849, [%rd348]`): the successor. -/
theorem nx_58 (hx : x 2250 = sptr g a) (ha : a + 61984 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 89, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 90, w, p,
        valueEx (valueEx x [(2155, v)]) [(2598, sptr g (swzN (a + 61984)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1056_cond (valueOf ⟨.load 89, w, p, valueEx x [(2155, v)]⟩))
    (f := after_load_89 L g ⟨.load 89, w, p, x⟩) (Thread.next_load_89 w p x e)
    fun _ => run_at 61984 (fun h1 h2 => r1056_ptr h1 h2) (by decide) hx ha

/-- Carry load 58: the event is the read of four bytes at the pointer's address. -/
theorem ev_58 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 89, w, p, x⟩ t) (hc : kernel.code[1055]? = some ins)
    (hf : Fires 1055 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2594 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1055, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2155) hf
    ((reg_x hat (r := 2594) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 59 (instruction 1060, `ld.b32 %r1848, [%rd352]`): the successor. -/
theorem nx_59 (hx : x 2250 = sptr g a) (ha : a + 58112 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 90, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 91, w, p,
        valueEx (valueEx x [(2154, v)]) [(2602, sptr g (swzN (a + 58112)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1061_cond (valueOf ⟨.load 90, w, p, valueEx x [(2154, v)]⟩))
    (f := after_load_90 L g ⟨.load 90, w, p, x⟩) (Thread.next_load_90 w p x e)
    fun _ => run_at 58112 (fun h1 h2 => r1061_ptr h1 h2) (by decide) hx ha

/-- Carry load 59: the event is the read of four bytes at the pointer's address. -/
theorem ev_59 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 90, w, p, x⟩ t) (hc : kernel.code[1060]? = some ins)
    (hf : Fires 1060 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2598 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1060, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2154) hf
    ((reg_x hat (r := 2598) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 60 (instruction 1065, `ld.b32 %r1847, [%rd356]`): the successor. -/
theorem nx_60 (hx : x 2250 = sptr g a) (ha : a + 58144 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 91, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 92, w, p,
        valueEx (valueEx x [(2153, v)]) [(2606, sptr g (swzN (a + 58144)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1066_cond (valueOf ⟨.load 91, w, p, valueEx x [(2153, v)]⟩))
    (f := after_load_91 L g ⟨.load 91, w, p, x⟩) (Thread.next_load_91 w p x e)
    fun _ => run_at 58144 (fun h1 h2 => r1066_ptr h1 h2) (by decide) hx ha

/-- Carry load 60: the event is the read of four bytes at the pointer's address. -/
theorem ev_60 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 91, w, p, x⟩ t) (hc : kernel.code[1065]? = some ins)
    (hf : Fires 1065 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2602 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1065, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2153) hf
    ((reg_x hat (r := 2602) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 61 (instruction 1070, `ld.b32 %r1846, [%rd360]`): the successor. -/
theorem nx_61 (hx : x 2250 = sptr g a) (ha : a + 62208 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 92, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 93, w, p,
        valueEx (valueEx x [(2152, v)]) [(2610, sptr g (swzN (a + 62208)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1071_cond (valueOf ⟨.load 92, w, p, valueEx x [(2152, v)]⟩))
    (f := after_load_92 L g ⟨.load 92, w, p, x⟩) (Thread.next_load_92 w p x e)
    fun _ => run_at 62208 (fun h1 h2 => r1071_ptr h1 h2) (by decide) hx ha

/-- Carry load 61: the event is the read of four bytes at the pointer's address. -/
theorem ev_61 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 92, w, p, x⟩ t) (hc : kernel.code[1070]? = some ins)
    (hf : Fires 1070 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2606 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1070, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2152) hf
    ((reg_x hat (r := 2606) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 62 (instruction 1075, `ld.b32 %r1845, [%rd364]`): the successor. -/
theorem nx_62 (hx : x 2250 = sptr g a) (ha : a + 62240 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 93, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 94, w, p,
        valueEx (valueEx x [(2151, v)]) [(2614, sptr g (swzN (a + 62240)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1076_cond (valueOf ⟨.load 93, w, p, valueEx x [(2151, v)]⟩))
    (f := after_load_93 L g ⟨.load 93, w, p, x⟩) (Thread.next_load_93 w p x e)
    fun _ => run_at 62240 (fun h1 h2 => r1076_ptr h1 h2) (by decide) hx ha

/-- Carry load 62: the event is the read of four bytes at the pointer's address. -/
theorem ev_62 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 93, w, p, x⟩ t) (hc : kernel.code[1075]? = some ins)
    (hf : Fires 1075 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2610 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1075, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2151) hf
    ((reg_x hat (r := 2610) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 63 (instruction 1080, `ld.b32 %r1844, [%rd368]`): the successor. -/
theorem nx_63 (hx : x 2250 = sptr g a) (ha : a + 65536 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 94, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 95, w, p,
        valueEx (valueEx x [(2150, v)]) [(2618, sptr g (swzN (a + 65536)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1081_cond (valueOf ⟨.load 94, w, p, valueEx x [(2150, v)]⟩))
    (f := after_load_94 L g ⟨.load 94, w, p, x⟩) (Thread.next_load_94 w p x e)
    fun _ => run_at 65536 (fun h1 h2 => r1081_ptr h1 h2) (by decide) hx ha

/-- Carry load 63: the event is the read of four bytes at the pointer's address. -/
theorem ev_63 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 94, w, p, x⟩ t) (hc : kernel.code[1080]? = some ins)
    (hf : Fires 1080 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2614 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1080, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2150) hf
    ((reg_x hat (r := 2614) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 64 (instruction 1085, `ld.b32 %r1843, [%rd372]`): the successor. -/
theorem nx_64 (hx : x 2250 = sptr g a) (ha : a + 65568 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 95, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 96, w, p,
        valueEx (valueEx x [(2149, v)]) [(2622, sptr g (swzN (a + 65568)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1086_cond (valueOf ⟨.load 95, w, p, valueEx x [(2149, v)]⟩))
    (f := after_load_95 L g ⟨.load 95, w, p, x⟩) (Thread.next_load_95 w p x e)
    fun _ => run_at 65568 (fun h1 h2 => r1086_ptr h1 h2) (by decide) hx ha

/-- Carry load 64: the event is the read of four bytes at the pointer's address. -/
theorem ev_64 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 95, w, p, x⟩ t) (hc : kernel.code[1085]? = some ins)
    (hf : Fires 1085 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2618 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1085, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2149) hf
    ((reg_x hat (r := 2618) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 65 (instruction 1090, `ld.b32 %r1842, [%rd376]`): the successor. -/
theorem nx_65 (hx : x 2250 = sptr g a) (ha : a + 69632 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 96, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 97, w, p,
        valueEx (valueEx x [(2148, v)]) [(2626, sptr g (swzN (a + 69632)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1091_cond (valueOf ⟨.load 96, w, p, valueEx x [(2148, v)]⟩))
    (f := after_load_96 L g ⟨.load 96, w, p, x⟩) (Thread.next_load_96 w p x e)
    fun _ => run_at 69632 (fun h1 h2 => r1091_ptr h1 h2) (by decide) hx ha

/-- Carry load 65: the event is the read of four bytes at the pointer's address. -/
theorem ev_65 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 96, w, p, x⟩ t) (hc : kernel.code[1090]? = some ins)
    (hf : Fires 1090 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2622 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1090, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2148) hf
    ((reg_x hat (r := 2622) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 66 (instruction 1095, `ld.b32 %r1841, [%rd380]`): the successor. -/
theorem nx_66 (hx : x 2250 = sptr g a) (ha : a + 69664 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 97, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 98, w, p,
        valueEx (valueEx x [(2147, v)]) [(2630, sptr g (swzN (a + 69664)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1096_cond (valueOf ⟨.load 97, w, p, valueEx x [(2147, v)]⟩))
    (f := after_load_97 L g ⟨.load 97, w, p, x⟩) (Thread.next_load_97 w p x e)
    fun _ => run_at 69664 (fun h1 h2 => r1096_ptr h1 h2) (by decide) hx ha

/-- Carry load 66: the event is the read of four bytes at the pointer's address. -/
theorem ev_66 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 97, w, p, x⟩ t) (hc : kernel.code[1095]? = some ins)
    (hf : Fires 1095 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2626 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1095, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2147) hf
    ((reg_x hat (r := 2626) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 67 (instruction 1100, `ld.b32 %r1840, [%rd384]`): the successor. -/
theorem nx_67 (hx : x 2250 = sptr g a) (ha : a + 65792 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 98, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 99, w, p,
        valueEx (valueEx x [(2146, v)]) [(2634, sptr g (swzN (a + 65792)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1101_cond (valueOf ⟨.load 98, w, p, valueEx x [(2146, v)]⟩))
    (f := after_load_98 L g ⟨.load 98, w, p, x⟩) (Thread.next_load_98 w p x e)
    fun _ => run_at 65792 (fun h1 h2 => r1101_ptr h1 h2) (by decide) hx ha

/-- Carry load 67: the event is the read of four bytes at the pointer's address. -/
theorem ev_67 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 98, w, p, x⟩ t) (hc : kernel.code[1100]? = some ins)
    (hf : Fires 1100 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2630 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1100, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2146) hf
    ((reg_x hat (r := 2630) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 68 (instruction 1105, `ld.b32 %r1839, [%rd388]`): the successor. -/
theorem nx_68 (hx : x 2250 = sptr g a) (ha : a + 65824 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 99, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 100, w, p,
        valueEx (valueEx x [(2145, v)]) [(2638, sptr g (swzN (a + 65824)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1106_cond (valueOf ⟨.load 99, w, p, valueEx x [(2145, v)]⟩))
    (f := after_load_99 L g ⟨.load 99, w, p, x⟩) (Thread.next_load_99 w p x e)
    fun _ => run_at 65824 (fun h1 h2 => r1106_ptr h1 h2) (by decide) hx ha

/-- Carry load 68: the event is the read of four bytes at the pointer's address. -/
theorem ev_68 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 99, w, p, x⟩ t) (hc : kernel.code[1105]? = some ins)
    (hf : Fires 1105 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2634 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1105, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2145) hf
    ((reg_x hat (r := 2634) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 69 (instruction 1110, `ld.b32 %r1838, [%rd392]`): the successor. -/
theorem nx_69 (hx : x 2250 = sptr g a) (ha : a + 69888 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 100, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 101, w, p,
        valueEx (valueEx x [(2144, v)]) [(2642, sptr g (swzN (a + 69888)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1111_cond (valueOf ⟨.load 100, w, p, valueEx x [(2144, v)]⟩))
    (f := after_load_100 L g ⟨.load 100, w, p, x⟩) (Thread.next_load_100 w p x e)
    fun _ => run_at 69888 (fun h1 h2 => r1111_ptr h1 h2) (by decide) hx ha

/-- Carry load 69: the event is the read of four bytes at the pointer's address. -/
theorem ev_69 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 100, w, p, x⟩ t) (hc : kernel.code[1110]? = some ins)
    (hf : Fires 1110 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2638 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1110, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2144) hf
    ((reg_x hat (r := 2638) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 70 (instruction 1115, `ld.b32 %r1837, [%rd396]`): the successor. -/
theorem nx_70 (hx : x 2250 = sptr g a) (ha : a + 69920 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 101, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 102, w, p,
        valueEx (valueEx x [(2143, v)]) [(2646, sptr g (swzN (a + 69920)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1116_cond (valueOf ⟨.load 101, w, p, valueEx x [(2143, v)]⟩))
    (f := after_load_101 L g ⟨.load 101, w, p, x⟩) (Thread.next_load_101 w p x e)
    fun _ => run_at 69920 (fun h1 h2 => r1116_ptr h1 h2) (by decide) hx ha

/-- Carry load 70: the event is the read of four bytes at the pointer's address. -/
theorem ev_70 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 101, w, p, x⟩ t) (hc : kernel.code[1115]? = some ins)
    (hf : Fires 1115 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2642 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1115, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2143) hf
    ((reg_x hat (r := 2642) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 71 (instruction 1120, `ld.b32 %r1836, [%rd400]`): the successor. -/
theorem nx_71 (hx : x 2250 = sptr g a) (ha : a + 66048 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 102, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 103, w, p,
        valueEx (valueEx x [(2142, v)]) [(2650, sptr g (swzN (a + 66048)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1121_cond (valueOf ⟨.load 102, w, p, valueEx x [(2142, v)]⟩))
    (f := after_load_102 L g ⟨.load 102, w, p, x⟩) (Thread.next_load_102 w p x e)
    fun _ => run_at 66048 (fun h1 h2 => r1121_ptr h1 h2) (by decide) hx ha

/-- Carry load 71: the event is the read of four bytes at the pointer's address. -/
theorem ev_71 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 102, w, p, x⟩ t) (hc : kernel.code[1120]? = some ins)
    (hf : Fires 1120 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2646 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1120, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2142) hf
    ((reg_x hat (r := 2646) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 72 (instruction 1125, `ld.b32 %r1835, [%rd404]`): the successor. -/
theorem nx_72 (hx : x 2250 = sptr g a) (ha : a + 66080 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 103, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 104, w, p,
        valueEx (valueEx x [(2141, v)]) [(2654, sptr g (swzN (a + 66080)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1126_cond (valueOf ⟨.load 103, w, p, valueEx x [(2141, v)]⟩))
    (f := after_load_103 L g ⟨.load 103, w, p, x⟩) (Thread.next_load_103 w p x e)
    fun _ => run_at 66080 (fun h1 h2 => r1126_ptr h1 h2) (by decide) hx ha

/-- Carry load 72: the event is the read of four bytes at the pointer's address. -/
theorem ev_72 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 103, w, p, x⟩ t) (hc : kernel.code[1125]? = some ins)
    (hf : Fires 1125 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2650 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1125, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2141) hf
    ((reg_x hat (r := 2650) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 73 (instruction 1130, `ld.b32 %r1834, [%rd408]`): the successor. -/
theorem nx_73 (hx : x 2250 = sptr g a) (ha : a + 70144 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 104, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 105, w, p,
        valueEx (valueEx x [(2140, v)]) [(2658, sptr g (swzN (a + 70144)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1131_cond (valueOf ⟨.load 104, w, p, valueEx x [(2140, v)]⟩))
    (f := after_load_104 L g ⟨.load 104, w, p, x⟩) (Thread.next_load_104 w p x e)
    fun _ => run_at 70144 (fun h1 h2 => r1131_ptr h1 h2) (by decide) hx ha

/-- Carry load 73: the event is the read of four bytes at the pointer's address. -/
theorem ev_73 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 104, w, p, x⟩ t) (hc : kernel.code[1130]? = some ins)
    (hf : Fires 1130 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2654 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1130, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2140) hf
    ((reg_x hat (r := 2654) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 74 (instruction 1135, `ld.b32 %r1833, [%rd412]`): the successor. -/
theorem nx_74 (hx : x 2250 = sptr g a) (ha : a + 70176 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 105, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 106, w, p,
        valueEx (valueEx x [(2139, v)]) [(2662, sptr g (swzN (a + 70176)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1136_cond (valueOf ⟨.load 105, w, p, valueEx x [(2139, v)]⟩))
    (f := after_load_105 L g ⟨.load 105, w, p, x⟩) (Thread.next_load_105 w p x e)
    fun _ => run_at 70176 (fun h1 h2 => r1136_ptr h1 h2) (by decide) hx ha

/-- Carry load 74: the event is the read of four bytes at the pointer's address. -/
theorem ev_74 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 105, w, p, x⟩ t) (hc : kernel.code[1135]? = some ins)
    (hf : Fires 1135 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2658 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1135, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2139) hf
    ((reg_x hat (r := 2658) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 75 (instruction 1140, `ld.b32 %r1832, [%rd416]`): the successor. -/
theorem nx_75 (hx : x 2250 = sptr g a) (ha : a + 66304 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 106, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 107, w, p,
        valueEx (valueEx x [(2138, v)]) [(2666, sptr g (swzN (a + 66304)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1141_cond (valueOf ⟨.load 106, w, p, valueEx x [(2138, v)]⟩))
    (f := after_load_106 L g ⟨.load 106, w, p, x⟩) (Thread.next_load_106 w p x e)
    fun _ => run_at 66304 (fun h1 h2 => r1141_ptr h1 h2) (by decide) hx ha

/-- Carry load 75: the event is the read of four bytes at the pointer's address. -/
theorem ev_75 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 106, w, p, x⟩ t) (hc : kernel.code[1140]? = some ins)
    (hf : Fires 1140 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2662 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1140, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2138) hf
    ((reg_x hat (r := 2662) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 76 (instruction 1145, `ld.b32 %r1831, [%rd420]`): the successor. -/
theorem nx_76 (hx : x 2250 = sptr g a) (ha : a + 66336 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 107, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 108, w, p,
        valueEx (valueEx x [(2137, v)]) [(2670, sptr g (swzN (a + 66336)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1146_cond (valueOf ⟨.load 107, w, p, valueEx x [(2137, v)]⟩))
    (f := after_load_107 L g ⟨.load 107, w, p, x⟩) (Thread.next_load_107 w p x e)
    fun _ => run_at 66336 (fun h1 h2 => r1146_ptr h1 h2) (by decide) hx ha

/-- Carry load 76: the event is the read of four bytes at the pointer's address. -/
theorem ev_76 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 107, w, p, x⟩ t) (hc : kernel.code[1145]? = some ins)
    (hf : Fires 1145 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2666 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1145, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2137) hf
    ((reg_x hat (r := 2666) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 77 (instruction 1150, `ld.b32 %r1830, [%rd424]`): the successor. -/
theorem nx_77 (hx : x 2250 = sptr g a) (ha : a + 70400 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 108, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 109, w, p,
        valueEx (valueEx x [(2136, v)]) [(2674, sptr g (swzN (a + 70400)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1151_cond (valueOf ⟨.load 108, w, p, valueEx x [(2136, v)]⟩))
    (f := after_load_108 L g ⟨.load 108, w, p, x⟩) (Thread.next_load_108 w p x e)
    fun _ => run_at 70400 (fun h1 h2 => r1151_ptr h1 h2) (by decide) hx ha

/-- Carry load 77: the event is the read of four bytes at the pointer's address. -/
theorem ev_77 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 108, w, p, x⟩ t) (hc : kernel.code[1150]? = some ins)
    (hf : Fires 1150 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2670 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1150, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2136) hf
    ((reg_x hat (r := 2670) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 78 (instruction 1155, `ld.b32 %r1829, [%rd428]`): the successor. -/
theorem nx_78 (hx : x 2250 = sptr g a) (ha : a + 70432 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 109, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 110, w, p,
        valueEx (valueEx x [(2135, v)]) [(2678, sptr g (swzN (a + 70432)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1156_cond (valueOf ⟨.load 109, w, p, valueEx x [(2135, v)]⟩))
    (f := after_load_109 L g ⟨.load 109, w, p, x⟩) (Thread.next_load_109 w p x e)
    fun _ => run_at 70432 (fun h1 h2 => r1156_ptr h1 h2) (by decide) hx ha

/-- Carry load 78: the event is the read of four bytes at the pointer's address. -/
theorem ev_78 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 109, w, p, x⟩ t) (hc : kernel.code[1155]? = some ins)
    (hf : Fires 1155 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2674 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1155, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2135) hf
    ((reg_x hat (r := 2674) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 79 (instruction 1160, `ld.b32 %r1828, [%rd432]`): the successor. -/
theorem nx_79 (hx : x 2250 = sptr g a) (ha : a + 73728 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 110, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 111, w, p,
        valueEx (valueEx x [(2134, v)]) [(2682, sptr g (swzN (a + 73728)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1161_cond (valueOf ⟨.load 110, w, p, valueEx x [(2134, v)]⟩))
    (f := after_load_110 L g ⟨.load 110, w, p, x⟩) (Thread.next_load_110 w p x e)
    fun _ => run_at 73728 (fun h1 h2 => r1161_ptr h1 h2) (by decide) hx ha

/-- Carry load 79: the event is the read of four bytes at the pointer's address. -/
theorem ev_79 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 110, w, p, x⟩ t) (hc : kernel.code[1160]? = some ins)
    (hf : Fires 1160 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2678 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1160, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2134) hf
    ((reg_x hat (r := 2678) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 80 (instruction 1165, `ld.b32 %r1827, [%rd436]`): the successor. -/
theorem nx_80 (hx : x 2250 = sptr g a) (ha : a + 73760 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 111, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 112, w, p,
        valueEx (valueEx x [(2133, v)]) [(2686, sptr g (swzN (a + 73760)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1166_cond (valueOf ⟨.load 111, w, p, valueEx x [(2133, v)]⟩))
    (f := after_load_111 L g ⟨.load 111, w, p, x⟩) (Thread.next_load_111 w p x e)
    fun _ => run_at 73760 (fun h1 h2 => r1166_ptr h1 h2) (by decide) hx ha

/-- Carry load 80: the event is the read of four bytes at the pointer's address. -/
theorem ev_80 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 111, w, p, x⟩ t) (hc : kernel.code[1165]? = some ins)
    (hf : Fires 1165 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2682 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1165, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2133) hf
    ((reg_x hat (r := 2682) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 81 (instruction 1170, `ld.b32 %r1826, [%rd440]`): the successor. -/
theorem nx_81 (hx : x 2250 = sptr g a) (ha : a + 77824 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 112, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 113, w, p,
        valueEx (valueEx x [(2132, v)]) [(2690, sptr g (swzN (a + 77824)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1171_cond (valueOf ⟨.load 112, w, p, valueEx x [(2132, v)]⟩))
    (f := after_load_112 L g ⟨.load 112, w, p, x⟩) (Thread.next_load_112 w p x e)
    fun _ => run_at 77824 (fun h1 h2 => r1171_ptr h1 h2) (by decide) hx ha

/-- Carry load 81: the event is the read of four bytes at the pointer's address. -/
theorem ev_81 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 112, w, p, x⟩ t) (hc : kernel.code[1170]? = some ins)
    (hf : Fires 1170 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2686 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1170, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2132) hf
    ((reg_x hat (r := 2686) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 82 (instruction 1175, `ld.b32 %r1825, [%rd444]`): the successor. -/
theorem nx_82 (hx : x 2250 = sptr g a) (ha : a + 77856 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 113, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 114, w, p,
        valueEx (valueEx x [(2131, v)]) [(2694, sptr g (swzN (a + 77856)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1176_cond (valueOf ⟨.load 113, w, p, valueEx x [(2131, v)]⟩))
    (f := after_load_113 L g ⟨.load 113, w, p, x⟩) (Thread.next_load_113 w p x e)
    fun _ => run_at 77856 (fun h1 h2 => r1176_ptr h1 h2) (by decide) hx ha

/-- Carry load 82: the event is the read of four bytes at the pointer's address. -/
theorem ev_82 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 113, w, p, x⟩ t) (hc : kernel.code[1175]? = some ins)
    (hf : Fires 1175 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2690 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1175, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2131) hf
    ((reg_x hat (r := 2690) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 83 (instruction 1180, `ld.b32 %r1824, [%rd448]`): the successor. -/
theorem nx_83 (hx : x 2250 = sptr g a) (ha : a + 73984 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 114, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 115, w, p,
        valueEx (valueEx x [(2130, v)]) [(2698, sptr g (swzN (a + 73984)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1181_cond (valueOf ⟨.load 114, w, p, valueEx x [(2130, v)]⟩))
    (f := after_load_114 L g ⟨.load 114, w, p, x⟩) (Thread.next_load_114 w p x e)
    fun _ => run_at 73984 (fun h1 h2 => r1181_ptr h1 h2) (by decide) hx ha

/-- Carry load 83: the event is the read of four bytes at the pointer's address. -/
theorem ev_83 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 114, w, p, x⟩ t) (hc : kernel.code[1180]? = some ins)
    (hf : Fires 1180 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2694 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1180, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2130) hf
    ((reg_x hat (r := 2694) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 84 (instruction 1185, `ld.b32 %r1823, [%rd452]`): the successor. -/
theorem nx_84 (hx : x 2250 = sptr g a) (ha : a + 74016 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 115, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 116, w, p,
        valueEx (valueEx x [(2129, v)]) [(2702, sptr g (swzN (a + 74016)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1186_cond (valueOf ⟨.load 115, w, p, valueEx x [(2129, v)]⟩))
    (f := after_load_115 L g ⟨.load 115, w, p, x⟩) (Thread.next_load_115 w p x e)
    fun _ => run_at 74016 (fun h1 h2 => r1186_ptr h1 h2) (by decide) hx ha

/-- Carry load 84: the event is the read of four bytes at the pointer's address. -/
theorem ev_84 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 115, w, p, x⟩ t) (hc : kernel.code[1185]? = some ins)
    (hf : Fires 1185 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2698 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1185, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2129) hf
    ((reg_x hat (r := 2698) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 85 (instruction 1190, `ld.b32 %r1822, [%rd456]`): the successor. -/
theorem nx_85 (hx : x 2250 = sptr g a) (ha : a + 78080 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 116, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 117, w, p,
        valueEx (valueEx x [(2128, v)]) [(2706, sptr g (swzN (a + 78080)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1191_cond (valueOf ⟨.load 116, w, p, valueEx x [(2128, v)]⟩))
    (f := after_load_116 L g ⟨.load 116, w, p, x⟩) (Thread.next_load_116 w p x e)
    fun _ => run_at 78080 (fun h1 h2 => r1191_ptr h1 h2) (by decide) hx ha

/-- Carry load 85: the event is the read of four bytes at the pointer's address. -/
theorem ev_85 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 116, w, p, x⟩ t) (hc : kernel.code[1190]? = some ins)
    (hf : Fires 1190 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2702 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1190, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2128) hf
    ((reg_x hat (r := 2702) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 86 (instruction 1195, `ld.b32 %r1821, [%rd460]`): the successor. -/
theorem nx_86 (hx : x 2250 = sptr g a) (ha : a + 78112 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 117, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 118, w, p,
        valueEx (valueEx x [(2127, v)]) [(2710, sptr g (swzN (a + 78112)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1196_cond (valueOf ⟨.load 117, w, p, valueEx x [(2127, v)]⟩))
    (f := after_load_117 L g ⟨.load 117, w, p, x⟩) (Thread.next_load_117 w p x e)
    fun _ => run_at 78112 (fun h1 h2 => r1196_ptr h1 h2) (by decide) hx ha

/-- Carry load 86: the event is the read of four bytes at the pointer's address. -/
theorem ev_86 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 117, w, p, x⟩ t) (hc : kernel.code[1195]? = some ins)
    (hf : Fires 1195 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2706 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1195, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2127) hf
    ((reg_x hat (r := 2706) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 87 (instruction 1200, `ld.b32 %r1820, [%rd464]`): the successor. -/
theorem nx_87 (hx : x 2250 = sptr g a) (ha : a + 74240 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 118, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 119, w, p,
        valueEx (valueEx x [(2126, v)]) [(2714, sptr g (swzN (a + 74240)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1201_cond (valueOf ⟨.load 118, w, p, valueEx x [(2126, v)]⟩))
    (f := after_load_118 L g ⟨.load 118, w, p, x⟩) (Thread.next_load_118 w p x e)
    fun _ => run_at 74240 (fun h1 h2 => r1201_ptr h1 h2) (by decide) hx ha

/-- Carry load 87: the event is the read of four bytes at the pointer's address. -/
theorem ev_87 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 118, w, p, x⟩ t) (hc : kernel.code[1200]? = some ins)
    (hf : Fires 1200 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2710 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1200, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2126) hf
    ((reg_x hat (r := 2710) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 88 (instruction 1205, `ld.b32 %r1819, [%rd468]`): the successor. -/
theorem nx_88 (hx : x 2250 = sptr g a) (ha : a + 74272 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 119, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 120, w, p,
        valueEx (valueEx x [(2125, v)]) [(2718, sptr g (swzN (a + 74272)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1206_cond (valueOf ⟨.load 119, w, p, valueEx x [(2125, v)]⟩))
    (f := after_load_119 L g ⟨.load 119, w, p, x⟩) (Thread.next_load_119 w p x e)
    fun _ => run_at 74272 (fun h1 h2 => r1206_ptr h1 h2) (by decide) hx ha

/-- Carry load 88: the event is the read of four bytes at the pointer's address. -/
theorem ev_88 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 119, w, p, x⟩ t) (hc : kernel.code[1205]? = some ins)
    (hf : Fires 1205 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2714 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1205, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2125) hf
    ((reg_x hat (r := 2714) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 89 (instruction 1210, `ld.b32 %r1818, [%rd472]`): the successor. -/
theorem nx_89 (hx : x 2250 = sptr g a) (ha : a + 78336 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 120, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 121, w, p,
        valueEx (valueEx x [(2124, v)]) [(2722, sptr g (swzN (a + 78336)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1211_cond (valueOf ⟨.load 120, w, p, valueEx x [(2124, v)]⟩))
    (f := after_load_120 L g ⟨.load 120, w, p, x⟩) (Thread.next_load_120 w p x e)
    fun _ => run_at 78336 (fun h1 h2 => r1211_ptr h1 h2) (by decide) hx ha

/-- Carry load 89: the event is the read of four bytes at the pointer's address. -/
theorem ev_89 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 120, w, p, x⟩ t) (hc : kernel.code[1210]? = some ins)
    (hf : Fires 1210 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2718 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1210, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2124) hf
    ((reg_x hat (r := 2718) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 90 (instruction 1215, `ld.b32 %r1817, [%rd476]`): the successor. -/
theorem nx_90 (hx : x 2250 = sptr g a) (ha : a + 78368 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 121, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 122, w, p,
        valueEx (valueEx x [(2123, v)]) [(2726, sptr g (swzN (a + 78368)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1216_cond (valueOf ⟨.load 121, w, p, valueEx x [(2123, v)]⟩))
    (f := after_load_121 L g ⟨.load 121, w, p, x⟩) (Thread.next_load_121 w p x e)
    fun _ => run_at 78368 (fun h1 h2 => r1216_ptr h1 h2) (by decide) hx ha

/-- Carry load 90: the event is the read of four bytes at the pointer's address. -/
theorem ev_90 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 121, w, p, x⟩ t) (hc : kernel.code[1215]? = some ins)
    (hf : Fires 1215 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2722 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1215, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2123) hf
    ((reg_x hat (r := 2722) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 91 (instruction 1220, `ld.b32 %r1816, [%rd480]`): the successor. -/
theorem nx_91 (hx : x 2250 = sptr g a) (ha : a + 74496 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 122, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 123, w, p,
        valueEx (valueEx x [(2122, v)]) [(2730, sptr g (swzN (a + 74496)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1221_cond (valueOf ⟨.load 122, w, p, valueEx x [(2122, v)]⟩))
    (f := after_load_122 L g ⟨.load 122, w, p, x⟩) (Thread.next_load_122 w p x e)
    fun _ => run_at 74496 (fun h1 h2 => r1221_ptr h1 h2) (by decide) hx ha

/-- Carry load 91: the event is the read of four bytes at the pointer's address. -/
theorem ev_91 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 122, w, p, x⟩ t) (hc : kernel.code[1220]? = some ins)
    (hf : Fires 1220 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2726 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1220, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2122) hf
    ((reg_x hat (r := 2726) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 92 (instruction 1225, `ld.b32 %r1815, [%rd484]`): the successor. -/
theorem nx_92 (hx : x 2250 = sptr g a) (ha : a + 74528 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 123, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 124, w, p,
        valueEx (valueEx x [(2121, v)]) [(2734, sptr g (swzN (a + 74528)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1226_cond (valueOf ⟨.load 123, w, p, valueEx x [(2121, v)]⟩))
    (f := after_load_123 L g ⟨.load 123, w, p, x⟩) (Thread.next_load_123 w p x e)
    fun _ => run_at 74528 (fun h1 h2 => r1226_ptr h1 h2) (by decide) hx ha

/-- Carry load 92: the event is the read of four bytes at the pointer's address. -/
theorem ev_92 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 123, w, p, x⟩ t) (hc : kernel.code[1225]? = some ins)
    (hf : Fires 1225 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2730 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1225, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2121) hf
    ((reg_x hat (r := 2730) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 93 (instruction 1230, `ld.b32 %r1814, [%rd488]`): the successor. -/
theorem nx_93 (hx : x 2250 = sptr g a) (ha : a + 78592 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 124, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 125, w, p,
        valueEx (valueEx x [(2120, v)]) [(2738, sptr g (swzN (a + 78592)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1231_cond (valueOf ⟨.load 124, w, p, valueEx x [(2120, v)]⟩))
    (f := after_load_124 L g ⟨.load 124, w, p, x⟩) (Thread.next_load_124 w p x e)
    fun _ => run_at 78592 (fun h1 h2 => r1231_ptr h1 h2) (by decide) hx ha

/-- Carry load 93: the event is the read of four bytes at the pointer's address. -/
theorem ev_93 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 124, w, p, x⟩ t) (hc : kernel.code[1230]? = some ins)
    (hf : Fires 1230 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2734 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1230, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2120) hf
    ((reg_x hat (r := 2734) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 94 (instruction 1235, `ld.b32 %r1813, [%rd492]`): the successor. -/
theorem nx_94 (hx : x 2250 = sptr g a) (ha : a + 78624 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 125, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 126, w, p,
        valueEx (valueEx x [(2119, v)]) [(2742, sptr g (swzN (a + 78624)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1236_cond (valueOf ⟨.load 125, w, p, valueEx x [(2119, v)]⟩))
    (f := after_load_125 L g ⟨.load 125, w, p, x⟩) (Thread.next_load_125 w p x e)
    fun _ => run_at 78624 (fun h1 h2 => r1236_ptr h1 h2) (by decide) hx ha

/-- Carry load 94: the event is the read of four bytes at the pointer's address. -/
theorem ev_94 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 125, w, p, x⟩ t) (hc : kernel.code[1235]? = some ins)
    (hf : Fires 1235 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2738 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1235, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2119) hf
    ((reg_x hat (r := 2738) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 95 (instruction 1240, `ld.b32 %r1812, [%rd496]`): the successor. -/
theorem nx_95 (hx : x 2250 = sptr g a) (ha : a + 81920 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 126, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 127, w, p,
        valueEx (valueEx x [(2118, v)]) [(2746, sptr g (swzN (a + 81920)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1241_cond (valueOf ⟨.load 126, w, p, valueEx x [(2118, v)]⟩))
    (f := after_load_126 L g ⟨.load 126, w, p, x⟩) (Thread.next_load_126 w p x e)
    fun _ => run_at 81920 (fun h1 h2 => r1241_ptr h1 h2) (by decide) hx ha

/-- Carry load 95: the event is the read of four bytes at the pointer's address. -/
theorem ev_95 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 126, w, p, x⟩ t) (hc : kernel.code[1240]? = some ins)
    (hf : Fires 1240 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2742 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1240, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2118) hf
    ((reg_x hat (r := 2742) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 96 (instruction 1245, `ld.b32 %r1908, [%rd500]`): the successor. -/
theorem nx_96 (hx : x 2250 = sptr g a) (ha : a + 81952 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 127, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 128, w, p,
        valueEx (valueEx x [(2214, v)]) [(2750, sptr g (swzN (a + 81952)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1246_cond (valueOf ⟨.load 127, w, p, valueEx x [(2214, v)]⟩))
    (f := after_load_127 L g ⟨.load 127, w, p, x⟩) (Thread.next_load_127 w p x e)
    fun _ => run_at 81952 (fun h1 h2 => r1246_ptr h1 h2) (by decide) hx ha

/-- Carry load 96: the event is the read of four bytes at the pointer's address. -/
theorem ev_96 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 127, w, p, x⟩ t) (hc : kernel.code[1245]? = some ins)
    (hf : Fires 1245 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2746 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1245, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2214) hf
    ((reg_x hat (r := 2746) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 97 (instruction 1250, `ld.b32 %r1909, [%rd504]`): the successor. -/
theorem nx_97 (hx : x 2250 = sptr g a) (ha : a + 86016 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 128, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 129, w, p,
        valueEx (valueEx x [(2215, v)]) [(2754, sptr g (swzN (a + 86016)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1251_cond (valueOf ⟨.load 128, w, p, valueEx x [(2215, v)]⟩))
    (f := after_load_128 L g ⟨.load 128, w, p, x⟩) (Thread.next_load_128 w p x e)
    fun _ => run_at 86016 (fun h1 h2 => r1251_ptr h1 h2) (by decide) hx ha

/-- Carry load 97: the event is the read of four bytes at the pointer's address. -/
theorem ev_97 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 128, w, p, x⟩ t) (hc : kernel.code[1250]? = some ins)
    (hf : Fires 1250 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2750 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1250, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2215) hf
    ((reg_x hat (r := 2750) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 98 (instruction 1255, `ld.b32 %r1910, [%rd508]`): the successor. -/
theorem nx_98 (hx : x 2250 = sptr g a) (ha : a + 86048 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 129, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 130, w, p,
        valueEx (valueEx x [(2216, v)]) [(2758, sptr g (swzN (a + 86048)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1256_cond (valueOf ⟨.load 129, w, p, valueEx x [(2216, v)]⟩))
    (f := after_load_129 L g ⟨.load 129, w, p, x⟩) (Thread.next_load_129 w p x e)
    fun _ => run_at 86048 (fun h1 h2 => r1256_ptr h1 h2) (by decide) hx ha

/-- Carry load 98: the event is the read of four bytes at the pointer's address. -/
theorem ev_98 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 129, w, p, x⟩ t) (hc : kernel.code[1255]? = some ins)
    (hf : Fires 1255 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2754 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1255, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2216) hf
    ((reg_x hat (r := 2754) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 99 (instruction 1260, `ld.b32 %r1911, [%rd512]`): the successor. -/
theorem nx_99 (hx : x 2250 = sptr g a) (ha : a + 82176 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 130, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 131, w, p,
        valueEx (valueEx x [(2217, v)]) [(2762, sptr g (swzN (a + 82176)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1261_cond (valueOf ⟨.load 130, w, p, valueEx x [(2217, v)]⟩))
    (f := after_load_130 L g ⟨.load 130, w, p, x⟩) (Thread.next_load_130 w p x e)
    fun _ => run_at 82176 (fun h1 h2 => r1261_ptr h1 h2) (by decide) hx ha

/-- Carry load 99: the event is the read of four bytes at the pointer's address. -/
theorem ev_99 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 130, w, p, x⟩ t) (hc : kernel.code[1260]? = some ins)
    (hf : Fires 1260 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2758 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1260, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2217) hf
    ((reg_x hat (r := 2758) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 100 (instruction 1265, `ld.b32 %r1912, [%rd516]`): the successor. -/
theorem nx_100 (hx : x 2250 = sptr g a) (ha : a + 82208 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 131, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 132, w, p,
        valueEx (valueEx x [(2218, v)]) [(2766, sptr g (swzN (a + 82208)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1266_cond (valueOf ⟨.load 131, w, p, valueEx x [(2218, v)]⟩))
    (f := after_load_131 L g ⟨.load 131, w, p, x⟩) (Thread.next_load_131 w p x e)
    fun _ => run_at 82208 (fun h1 h2 => r1266_ptr h1 h2) (by decide) hx ha

/-- Carry load 100: the event is the read of four bytes at the pointer's address. -/
theorem ev_100 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 131, w, p, x⟩ t) (hc : kernel.code[1265]? = some ins)
    (hf : Fires 1265 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2762 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1265, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2218) hf
    ((reg_x hat (r := 2762) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 101 (instruction 1270, `ld.b32 %r1913, [%rd520]`): the successor. -/
theorem nx_101 (hx : x 2250 = sptr g a) (ha : a + 86272 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 132, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 133, w, p,
        valueEx (valueEx x [(2219, v)]) [(2770, sptr g (swzN (a + 86272)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1271_cond (valueOf ⟨.load 132, w, p, valueEx x [(2219, v)]⟩))
    (f := after_load_132 L g ⟨.load 132, w, p, x⟩) (Thread.next_load_132 w p x e)
    fun _ => run_at 86272 (fun h1 h2 => r1271_ptr h1 h2) (by decide) hx ha

/-- Carry load 101: the event is the read of four bytes at the pointer's address. -/
theorem ev_101 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 132, w, p, x⟩ t) (hc : kernel.code[1270]? = some ins)
    (hf : Fires 1270 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2766 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1270, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2219) hf
    ((reg_x hat (r := 2766) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 102 (instruction 1275, `ld.b32 %r1914, [%rd524]`): the successor. -/
theorem nx_102 (hx : x 2250 = sptr g a) (ha : a + 86304 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 133, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 134, w, p,
        valueEx (valueEx x [(2220, v)]) [(2774, sptr g (swzN (a + 86304)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1276_cond (valueOf ⟨.load 133, w, p, valueEx x [(2220, v)]⟩))
    (f := after_load_133 L g ⟨.load 133, w, p, x⟩) (Thread.next_load_133 w p x e)
    fun _ => run_at 86304 (fun h1 h2 => r1276_ptr h1 h2) (by decide) hx ha

/-- Carry load 102: the event is the read of four bytes at the pointer's address. -/
theorem ev_102 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 133, w, p, x⟩ t) (hc : kernel.code[1275]? = some ins)
    (hf : Fires 1275 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2770 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1275, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2220) hf
    ((reg_x hat (r := 2770) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 103 (instruction 1280, `ld.b32 %r1915, [%rd528]`): the successor. -/
theorem nx_103 (hx : x 2250 = sptr g a) (ha : a + 82432 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 134, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 135, w, p,
        valueEx (valueEx x [(2221, v)]) [(2778, sptr g (swzN (a + 82432)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1281_cond (valueOf ⟨.load 134, w, p, valueEx x [(2221, v)]⟩))
    (f := after_load_134 L g ⟨.load 134, w, p, x⟩) (Thread.next_load_134 w p x e)
    fun _ => run_at 82432 (fun h1 h2 => r1281_ptr h1 h2) (by decide) hx ha

/-- Carry load 103: the event is the read of four bytes at the pointer's address. -/
theorem ev_103 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 134, w, p, x⟩ t) (hc : kernel.code[1280]? = some ins)
    (hf : Fires 1280 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2774 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1280, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2221) hf
    ((reg_x hat (r := 2774) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 104 (instruction 1285, `ld.b32 %r1916, [%rd532]`): the successor. -/
theorem nx_104 (hx : x 2250 = sptr g a) (ha : a + 82464 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 135, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 136, w, p,
        valueEx (valueEx x [(2222, v)]) [(2782, sptr g (swzN (a + 82464)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1286_cond (valueOf ⟨.load 135, w, p, valueEx x [(2222, v)]⟩))
    (f := after_load_135 L g ⟨.load 135, w, p, x⟩) (Thread.next_load_135 w p x e)
    fun _ => run_at 82464 (fun h1 h2 => r1286_ptr h1 h2) (by decide) hx ha

/-- Carry load 104: the event is the read of four bytes at the pointer's address. -/
theorem ev_104 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 135, w, p, x⟩ t) (hc : kernel.code[1285]? = some ins)
    (hf : Fires 1285 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2778 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1285, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2222) hf
    ((reg_x hat (r := 2778) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 105 (instruction 1290, `ld.b32 %r1917, [%rd536]`): the successor. -/
theorem nx_105 (hx : x 2250 = sptr g a) (ha : a + 86528 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 136, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 137, w, p,
        valueEx (valueEx x [(2223, v)]) [(2786, sptr g (swzN (a + 86528)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1291_cond (valueOf ⟨.load 136, w, p, valueEx x [(2223, v)]⟩))
    (f := after_load_136 L g ⟨.load 136, w, p, x⟩) (Thread.next_load_136 w p x e)
    fun _ => run_at 86528 (fun h1 h2 => r1291_ptr h1 h2) (by decide) hx ha

/-- Carry load 105: the event is the read of four bytes at the pointer's address. -/
theorem ev_105 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 136, w, p, x⟩ t) (hc : kernel.code[1290]? = some ins)
    (hf : Fires 1290 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2782 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1290, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2223) hf
    ((reg_x hat (r := 2782) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 106 (instruction 1295, `ld.b32 %r1918, [%rd540]`): the successor. -/
theorem nx_106 (hx : x 2250 = sptr g a) (ha : a + 86560 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 137, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 138, w, p,
        valueEx (valueEx x [(2224, v)]) [(2790, sptr g (swzN (a + 86560)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1296_cond (valueOf ⟨.load 137, w, p, valueEx x [(2224, v)]⟩))
    (f := after_load_137 L g ⟨.load 137, w, p, x⟩) (Thread.next_load_137 w p x e)
    fun _ => run_at 86560 (fun h1 h2 => r1296_ptr h1 h2) (by decide) hx ha

/-- Carry load 106: the event is the read of four bytes at the pointer's address. -/
theorem ev_106 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 137, w, p, x⟩ t) (hc : kernel.code[1295]? = some ins)
    (hf : Fires 1295 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2786 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1295, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2224) hf
    ((reg_x hat (r := 2786) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 107 (instruction 1300, `ld.b32 %r1919, [%rd544]`): the successor. -/
theorem nx_107 (hx : x 2250 = sptr g a) (ha : a + 82688 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 138, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 139, w, p,
        valueEx (valueEx x [(2225, v)]) [(2794, sptr g (swzN (a + 82688)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1301_cond (valueOf ⟨.load 138, w, p, valueEx x [(2225, v)]⟩))
    (f := after_load_138 L g ⟨.load 138, w, p, x⟩) (Thread.next_load_138 w p x e)
    fun _ => run_at 82688 (fun h1 h2 => r1301_ptr h1 h2) (by decide) hx ha

/-- Carry load 107: the event is the read of four bytes at the pointer's address. -/
theorem ev_107 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 138, w, p, x⟩ t) (hc : kernel.code[1300]? = some ins)
    (hf : Fires 1300 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2790 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1300, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2225) hf
    ((reg_x hat (r := 2790) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 108 (instruction 1305, `ld.b32 %r1920, [%rd548]`): the successor. -/
theorem nx_108 (hx : x 2250 = sptr g a) (ha : a + 82720 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 139, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 140, w, p,
        valueEx (valueEx x [(2226, v)]) [(2798, sptr g (swzN (a + 82720)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1306_cond (valueOf ⟨.load 139, w, p, valueEx x [(2226, v)]⟩))
    (f := after_load_139 L g ⟨.load 139, w, p, x⟩) (Thread.next_load_139 w p x e)
    fun _ => run_at 82720 (fun h1 h2 => r1306_ptr h1 h2) (by decide) hx ha

/-- Carry load 108: the event is the read of four bytes at the pointer's address. -/
theorem ev_108 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 139, w, p, x⟩ t) (hc : kernel.code[1305]? = some ins)
    (hf : Fires 1305 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2794 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1305, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2226) hf
    ((reg_x hat (r := 2794) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 109 (instruction 1310, `ld.b32 %r1921, [%rd552]`): the successor. -/
theorem nx_109 (hx : x 2250 = sptr g a) (ha : a + 86784 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 140, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 141, w, p,
        valueEx (valueEx x [(2227, v)]) [(2802, sptr g (swzN (a + 86784)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1311_cond (valueOf ⟨.load 140, w, p, valueEx x [(2227, v)]⟩))
    (f := after_load_140 L g ⟨.load 140, w, p, x⟩) (Thread.next_load_140 w p x e)
    fun _ => run_at 86784 (fun h1 h2 => r1311_ptr h1 h2) (by decide) hx ha

/-- Carry load 109: the event is the read of four bytes at the pointer's address. -/
theorem ev_109 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 140, w, p, x⟩ t) (hc : kernel.code[1310]? = some ins)
    (hf : Fires 1310 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2798 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1310, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2227) hf
    ((reg_x hat (r := 2798) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 110 (instruction 1315, `ld.b32 %r1922, [%rd556]`): the successor. -/
theorem nx_110 (hx : x 2250 = sptr g a) (ha : a + 86816 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 141, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 142, w, p,
        valueEx (valueEx x [(2228, v)]) [(2806, sptr g (swzN (a + 86816)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1316_cond (valueOf ⟨.load 141, w, p, valueEx x [(2228, v)]⟩))
    (f := after_load_141 L g ⟨.load 141, w, p, x⟩) (Thread.next_load_141 w p x e)
    fun _ => run_at 86816 (fun h1 h2 => r1316_ptr h1 h2) (by decide) hx ha

/-- Carry load 110: the event is the read of four bytes at the pointer's address. -/
theorem ev_110 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 141, w, p, x⟩ t) (hc : kernel.code[1315]? = some ins)
    (hf : Fires 1315 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2802 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1315, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2228) hf
    ((reg_x hat (r := 2802) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 111 (instruction 1320, `ld.b32 %r1923, [%rd560]`): the successor. -/
theorem nx_111 (hx : x 2250 = sptr g a) (ha : a + 90112 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 142, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 143, w, p,
        valueEx (valueEx x [(2229, v)]) [(2810, sptr g (swzN (a + 90112)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1321_cond (valueOf ⟨.load 142, w, p, valueEx x [(2229, v)]⟩))
    (f := after_load_142 L g ⟨.load 142, w, p, x⟩) (Thread.next_load_142 w p x e)
    fun _ => run_at 90112 (fun h1 h2 => r1321_ptr h1 h2) (by decide) hx ha

/-- Carry load 111: the event is the read of four bytes at the pointer's address. -/
theorem ev_111 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 142, w, p, x⟩ t) (hc : kernel.code[1320]? = some ins)
    (hf : Fires 1320 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2806 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1320, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2229) hf
    ((reg_x hat (r := 2806) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 112 (instruction 1325, `ld.b32 %r1924, [%rd564]`): the successor. -/
theorem nx_112 (hx : x 2250 = sptr g a) (ha : a + 90144 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 143, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 144, w, p,
        valueEx (valueEx x [(2230, v)]) [(2814, sptr g (swzN (a + 90144)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1326_cond (valueOf ⟨.load 143, w, p, valueEx x [(2230, v)]⟩))
    (f := after_load_143 L g ⟨.load 143, w, p, x⟩) (Thread.next_load_143 w p x e)
    fun _ => run_at 90144 (fun h1 h2 => r1326_ptr h1 h2) (by decide) hx ha

/-- Carry load 112: the event is the read of four bytes at the pointer's address. -/
theorem ev_112 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 143, w, p, x⟩ t) (hc : kernel.code[1325]? = some ins)
    (hf : Fires 1325 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2810 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1325, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2230) hf
    ((reg_x hat (r := 2810) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 113 (instruction 1330, `ld.b32 %r1925, [%rd568]`): the successor. -/
theorem nx_113 (hx : x 2250 = sptr g a) (ha : a + 94208 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 144, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 145, w, p,
        valueEx (valueEx x [(2231, v)]) [(2818, sptr g (swzN (a + 94208)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1331_cond (valueOf ⟨.load 144, w, p, valueEx x [(2231, v)]⟩))
    (f := after_load_144 L g ⟨.load 144, w, p, x⟩) (Thread.next_load_144 w p x e)
    fun _ => run_at 94208 (fun h1 h2 => r1331_ptr h1 h2) (by decide) hx ha

/-- Carry load 113: the event is the read of four bytes at the pointer's address. -/
theorem ev_113 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 144, w, p, x⟩ t) (hc : kernel.code[1330]? = some ins)
    (hf : Fires 1330 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2814 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1330, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2231) hf
    ((reg_x hat (r := 2814) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 114 (instruction 1335, `ld.b32 %r1926, [%rd572]`): the successor. -/
theorem nx_114 (hx : x 2250 = sptr g a) (ha : a + 94240 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 145, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 146, w, p,
        valueEx (valueEx x [(2232, v)]) [(2822, sptr g (swzN (a + 94240)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1336_cond (valueOf ⟨.load 145, w, p, valueEx x [(2232, v)]⟩))
    (f := after_load_145 L g ⟨.load 145, w, p, x⟩) (Thread.next_load_145 w p x e)
    fun _ => run_at 94240 (fun h1 h2 => r1336_ptr h1 h2) (by decide) hx ha

/-- Carry load 114: the event is the read of four bytes at the pointer's address. -/
theorem ev_114 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 145, w, p, x⟩ t) (hc : kernel.code[1335]? = some ins)
    (hf : Fires 1335 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2818 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1335, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2232) hf
    ((reg_x hat (r := 2818) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 115 (instruction 1340, `ld.b32 %r1927, [%rd576]`): the successor. -/
theorem nx_115 (hx : x 2250 = sptr g a) (ha : a + 90368 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 146, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 147, w, p,
        valueEx (valueEx x [(2233, v)]) [(2826, sptr g (swzN (a + 90368)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1341_cond (valueOf ⟨.load 146, w, p, valueEx x [(2233, v)]⟩))
    (f := after_load_146 L g ⟨.load 146, w, p, x⟩) (Thread.next_load_146 w p x e)
    fun _ => run_at 90368 (fun h1 h2 => r1341_ptr h1 h2) (by decide) hx ha

/-- Carry load 115: the event is the read of four bytes at the pointer's address. -/
theorem ev_115 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 146, w, p, x⟩ t) (hc : kernel.code[1340]? = some ins)
    (hf : Fires 1340 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2822 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1340, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2233) hf
    ((reg_x hat (r := 2822) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 116 (instruction 1345, `ld.b32 %r1928, [%rd580]`): the successor. -/
theorem nx_116 (hx : x 2250 = sptr g a) (ha : a + 90400 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 147, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 148, w, p,
        valueEx (valueEx x [(2234, v)]) [(2830, sptr g (swzN (a + 90400)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1346_cond (valueOf ⟨.load 147, w, p, valueEx x [(2234, v)]⟩))
    (f := after_load_147 L g ⟨.load 147, w, p, x⟩) (Thread.next_load_147 w p x e)
    fun _ => run_at 90400 (fun h1 h2 => r1346_ptr h1 h2) (by decide) hx ha

/-- Carry load 116: the event is the read of four bytes at the pointer's address. -/
theorem ev_116 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 147, w, p, x⟩ t) (hc : kernel.code[1345]? = some ins)
    (hf : Fires 1345 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2826 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1345, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2234) hf
    ((reg_x hat (r := 2826) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 117 (instruction 1350, `ld.b32 %r1929, [%rd584]`): the successor. -/
theorem nx_117 (hx : x 2250 = sptr g a) (ha : a + 94464 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 148, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 149, w, p,
        valueEx (valueEx x [(2235, v)]) [(2834, sptr g (swzN (a + 94464)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1351_cond (valueOf ⟨.load 148, w, p, valueEx x [(2235, v)]⟩))
    (f := after_load_148 L g ⟨.load 148, w, p, x⟩) (Thread.next_load_148 w p x e)
    fun _ => run_at 94464 (fun h1 h2 => r1351_ptr h1 h2) (by decide) hx ha

/-- Carry load 117: the event is the read of four bytes at the pointer's address. -/
theorem ev_117 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 148, w, p, x⟩ t) (hc : kernel.code[1350]? = some ins)
    (hf : Fires 1350 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2830 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1350, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2235) hf
    ((reg_x hat (r := 2830) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 118 (instruction 1355, `ld.b32 %r1930, [%rd588]`): the successor. -/
theorem nx_118 (hx : x 2250 = sptr g a) (ha : a + 94496 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 149, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 150, w, p,
        valueEx (valueEx x [(2236, v)]) [(2838, sptr g (swzN (a + 94496)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1356_cond (valueOf ⟨.load 149, w, p, valueEx x [(2236, v)]⟩))
    (f := after_load_149 L g ⟨.load 149, w, p, x⟩) (Thread.next_load_149 w p x e)
    fun _ => run_at 94496 (fun h1 h2 => r1356_ptr h1 h2) (by decide) hx ha

/-- Carry load 118: the event is the read of four bytes at the pointer's address. -/
theorem ev_118 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 149, w, p, x⟩ t) (hc : kernel.code[1355]? = some ins)
    (hf : Fires 1355 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2834 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1355, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2236) hf
    ((reg_x hat (r := 2834) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 119 (instruction 1360, `ld.b32 %r1931, [%rd592]`): the successor. -/
theorem nx_119 (hx : x 2250 = sptr g a) (ha : a + 90624 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 150, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 151, w, p,
        valueEx (valueEx x [(2237, v)]) [(2842, sptr g (swzN (a + 90624)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1361_cond (valueOf ⟨.load 150, w, p, valueEx x [(2237, v)]⟩))
    (f := after_load_150 L g ⟨.load 150, w, p, x⟩) (Thread.next_load_150 w p x e)
    fun _ => run_at 90624 (fun h1 h2 => r1361_ptr h1 h2) (by decide) hx ha

/-- Carry load 119: the event is the read of four bytes at the pointer's address. -/
theorem ev_119 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 150, w, p, x⟩ t) (hc : kernel.code[1360]? = some ins)
    (hf : Fires 1360 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2838 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1360, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2237) hf
    ((reg_x hat (r := 2838) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 120 (instruction 1365, `ld.b32 %r1932, [%rd596]`): the successor. -/
theorem nx_120 (hx : x 2250 = sptr g a) (ha : a + 90656 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 151, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 152, w, p,
        valueEx (valueEx x [(2238, v)]) [(2846, sptr g (swzN (a + 90656)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1366_cond (valueOf ⟨.load 151, w, p, valueEx x [(2238, v)]⟩))
    (f := after_load_151 L g ⟨.load 151, w, p, x⟩) (Thread.next_load_151 w p x e)
    fun _ => run_at 90656 (fun h1 h2 => r1366_ptr h1 h2) (by decide) hx ha

/-- Carry load 120: the event is the read of four bytes at the pointer's address. -/
theorem ev_120 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 151, w, p, x⟩ t) (hc : kernel.code[1365]? = some ins)
    (hf : Fires 1365 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2842 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1365, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2238) hf
    ((reg_x hat (r := 2842) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 121 (instruction 1370, `ld.b32 %r1933, [%rd600]`): the successor. -/
theorem nx_121 (hx : x 2250 = sptr g a) (ha : a + 94720 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 152, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 153, w, p,
        valueEx (valueEx x [(2239, v)]) [(2850, sptr g (swzN (a + 94720)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1371_cond (valueOf ⟨.load 152, w, p, valueEx x [(2239, v)]⟩))
    (f := after_load_152 L g ⟨.load 152, w, p, x⟩) (Thread.next_load_152 w p x e)
    fun _ => run_at 94720 (fun h1 h2 => r1371_ptr h1 h2) (by decide) hx ha

/-- Carry load 121: the event is the read of four bytes at the pointer's address. -/
theorem ev_121 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 152, w, p, x⟩ t) (hc : kernel.code[1370]? = some ins)
    (hf : Fires 1370 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2846 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1370, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2239) hf
    ((reg_x hat (r := 2846) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 122 (instruction 1375, `ld.b32 %r1934, [%rd604]`): the successor. -/
theorem nx_122 (hx : x 2250 = sptr g a) (ha : a + 94752 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 153, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 154, w, p,
        valueEx (valueEx x [(2240, v)]) [(2854, sptr g (swzN (a + 94752)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1376_cond (valueOf ⟨.load 153, w, p, valueEx x [(2240, v)]⟩))
    (f := after_load_153 L g ⟨.load 153, w, p, x⟩) (Thread.next_load_153 w p x e)
    fun _ => run_at 94752 (fun h1 h2 => r1376_ptr h1 h2) (by decide) hx ha

/-- Carry load 122: the event is the read of four bytes at the pointer's address. -/
theorem ev_122 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 153, w, p, x⟩ t) (hc : kernel.code[1375]? = some ins)
    (hf : Fires 1375 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2850 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1375, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2240) hf
    ((reg_x hat (r := 2850) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 123 (instruction 1380, `ld.b32 %r1935, [%rd608]`): the successor. -/
theorem nx_123 (hx : x 2250 = sptr g a) (ha : a + 90880 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 154, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 155, w, p,
        valueEx (valueEx x [(2241, v)]) [(2858, sptr g (swzN (a + 90880)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1381_cond (valueOf ⟨.load 154, w, p, valueEx x [(2241, v)]⟩))
    (f := after_load_154 L g ⟨.load 154, w, p, x⟩) (Thread.next_load_154 w p x e)
    fun _ => run_at 90880 (fun h1 h2 => r1381_ptr h1 h2) (by decide) hx ha

/-- Carry load 123: the event is the read of four bytes at the pointer's address. -/
theorem ev_123 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 154, w, p, x⟩ t) (hc : kernel.code[1380]? = some ins)
    (hf : Fires 1380 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2854 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1380, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2241) hf
    ((reg_x hat (r := 2854) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 124 (instruction 1385, `ld.b32 %r1936, [%rd612]`): the successor. -/
theorem nx_124 (hx : x 2250 = sptr g a) (ha : a + 90912 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 155, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 156, w, p,
        valueEx (valueEx x [(2242, v)]) [(2862, sptr g (swzN (a + 90912)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1386_cond (valueOf ⟨.load 155, w, p, valueEx x [(2242, v)]⟩))
    (f := after_load_155 L g ⟨.load 155, w, p, x⟩) (Thread.next_load_155 w p x e)
    fun _ => run_at 90912 (fun h1 h2 => r1386_ptr h1 h2) (by decide) hx ha

/-- Carry load 124: the event is the read of four bytes at the pointer's address. -/
theorem ev_124 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 155, w, p, x⟩ t) (hc : kernel.code[1385]? = some ins)
    (hf : Fires 1385 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2858 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1385, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2242) hf
    ((reg_x hat (r := 2858) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 125 (instruction 1390, `ld.b32 %r1937, [%rd616]`): the successor. -/
theorem nx_125 (hx : x 2250 = sptr g a) (ha : a + 94976 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 156, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 157, w, p,
        valueEx (valueEx x [(2243, v)]) [(2866, sptr g (swzN (a + 94976)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1391_cond (valueOf ⟨.load 156, w, p, valueEx x [(2243, v)]⟩))
    (f := after_load_156 L g ⟨.load 156, w, p, x⟩) (Thread.next_load_156 w p x e)
    fun _ => run_at 94976 (fun h1 h2 => r1391_ptr h1 h2) (by decide) hx ha

/-- Carry load 125: the event is the read of four bytes at the pointer's address. -/
theorem ev_125 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 156, w, p, x⟩ t) (hc : kernel.code[1390]? = some ins)
    (hf : Fires 1390 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2862 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1390, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2243) hf
    ((reg_x hat (r := 2862) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 126 (instruction 1395, `ld.b32 %r1938, [%rd620]`): the successor. -/
theorem nx_126 (hx : x 2250 = sptr g a) (ha : a + 95008 < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨.load 157, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.load 158, w, p,
        valueEx (valueEx x [(2244, v)]) [(2870, sptr g (swzN (a + 95008)))]⟩ :=
  ldNext_run
    (c := fun v => Run.r1396_cond (valueOf ⟨.load 157, w, p, valueEx x [(2244, v)]⟩))
    (f := after_load_157 L g ⟨.load 157, w, p, x⟩) (Thread.next_load_157 w p x e)
    fun _ => run_at 95008 (fun h1 h2 => r1396_ptr h1 h2) (by decide) hx ha

/-- Carry load 126: the event is the read of four bytes at the pointer's address. -/
theorem ev_126 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 157, w, p, x⟩ t) (hc : kernel.code[1395]? = some ins)
    (hf : Fires 1395 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2866 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1395, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2244) hf
    ((reg_x hat (r := 2866) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-- Carry load 127 (instruction 1400, `ld.b32 %r1939, [%rd624]`): the successor. -/
theorem nx_127 (e : Event) :
    Thread.next L g ⟨.load 158, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.fenceProxy 1, w, p, valueEx x [(2245, v)]⟩ :=
  ldNext_last (Thread.next_load_158 w p x e)

/-- Carry load 127: the event is the read of four bytes at the pointer's address. -/
theorem ev_127 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hat : (code L g).AtD ⟨.load 158, w, p, x⟩ t) (hc : kernel.code[1400]? = some ins)
    (hf : Fires 1400 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x 2870 = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨1400, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_gld hpre hg (d := 2245) hf
    ((reg_x hat (r := 2870) (by lit_mem) rfl).trans (congrArg some hx)) h1 h2 hat.2.1

/-! ### The loads as one family -/

/-- **The successor at carry load `j < 127`**: the event is a read whose four bytes have a
value `v`; the next state is at load `j + 1`, with `v` in the carry register of load `j` and
the pointer to the swizzled address of the base plus the constant of load `j + 1` in the
pointer slot of load `j + 1`. Hypotheses: the slot of `%rd4` holds the base pointer `sptr g a`,
and the address before the swizzle is inside the window. -/
theorem next_ld {j : Nat} (hj : j < 127) (hx : x 2250 = sptr g a)
    (ha : a + kOf (j + 1) < 2 ^ 32) (e : Event) :
    Thread.next L g ⟨ldSite j, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨ldSite (j + 1), w, p, valueEx (valueEx x [(dstReg j, v)])
        [(ptrReg (j + 1), sptr g (swzN (a + kOf (j + 1))))]⟩ := by
  interval_cases j
  · exact nx_0 hx ha e
  · exact nx_1 hx ha e
  · exact nx_2 hx ha e
  · exact nx_3 hx ha e
  · exact nx_4 hx ha e
  · exact nx_5 hx ha e
  · exact nx_6 hx ha e
  · exact nx_7 hx ha e
  · exact nx_8 hx ha e
  · exact nx_9 hx ha e
  · exact nx_10 hx ha e
  · exact nx_11 hx ha e
  · exact nx_12 hx ha e
  · exact nx_13 hx ha e
  · exact nx_14 hx ha e
  · exact nx_15 hx ha e
  · exact nx_16 hx ha e
  · exact nx_17 hx ha e
  · exact nx_18 hx ha e
  · exact nx_19 hx ha e
  · exact nx_20 hx ha e
  · exact nx_21 hx ha e
  · exact nx_22 hx ha e
  · exact nx_23 hx ha e
  · exact nx_24 hx ha e
  · exact nx_25 hx ha e
  · exact nx_26 hx ha e
  · exact nx_27 hx ha e
  · exact nx_28 hx ha e
  · exact nx_29 hx ha e
  · exact nx_30 hx ha e
  · exact nx_31 hx ha e
  · exact nx_32 hx ha e
  · exact nx_33 hx ha e
  · exact nx_34 hx ha e
  · exact nx_35 hx ha e
  · exact nx_36 hx ha e
  · exact nx_37 hx ha e
  · exact nx_38 hx ha e
  · exact nx_39 hx ha e
  · exact nx_40 hx ha e
  · exact nx_41 hx ha e
  · exact nx_42 hx ha e
  · exact nx_43 hx ha e
  · exact nx_44 hx ha e
  · exact nx_45 hx ha e
  · exact nx_46 hx ha e
  · exact nx_47 hx ha e
  · exact nx_48 hx ha e
  · exact nx_49 hx ha e
  · exact nx_50 hx ha e
  · exact nx_51 hx ha e
  · exact nx_52 hx ha e
  · exact nx_53 hx ha e
  · exact nx_54 hx ha e
  · exact nx_55 hx ha e
  · exact nx_56 hx ha e
  · exact nx_57 hx ha e
  · exact nx_58 hx ha e
  · exact nx_59 hx ha e
  · exact nx_60 hx ha e
  · exact nx_61 hx ha e
  · exact nx_62 hx ha e
  · exact nx_63 hx ha e
  · exact nx_64 hx ha e
  · exact nx_65 hx ha e
  · exact nx_66 hx ha e
  · exact nx_67 hx ha e
  · exact nx_68 hx ha e
  · exact nx_69 hx ha e
  · exact nx_70 hx ha e
  · exact nx_71 hx ha e
  · exact nx_72 hx ha e
  · exact nx_73 hx ha e
  · exact nx_74 hx ha e
  · exact nx_75 hx ha e
  · exact nx_76 hx ha e
  · exact nx_77 hx ha e
  · exact nx_78 hx ha e
  · exact nx_79 hx ha e
  · exact nx_80 hx ha e
  · exact nx_81 hx ha e
  · exact nx_82 hx ha e
  · exact nx_83 hx ha e
  · exact nx_84 hx ha e
  · exact nx_85 hx ha e
  · exact nx_86 hx ha e
  · exact nx_87 hx ha e
  · exact nx_88 hx ha e
  · exact nx_89 hx ha e
  · exact nx_90 hx ha e
  · exact nx_91 hx ha e
  · exact nx_92 hx ha e
  · exact nx_93 hx ha e
  · exact nx_94 hx ha e
  · exact nx_95 hx ha e
  · exact nx_96 hx ha e
  · exact nx_97 hx ha e
  · exact nx_98 hx ha e
  · exact nx_99 hx ha e
  · exact nx_100 hx ha e
  · exact nx_101 hx ha e
  · exact nx_102 hx ha e
  · exact nx_103 hx ha e
  · exact nx_104 hx ha e
  · exact nx_105 hx ha e
  · exact nx_106 hx ha e
  · exact nx_107 hx ha e
  · exact nx_108 hx ha e
  · exact nx_109 hx ha e
  · exact nx_110 hx ha e
  · exact nx_111 hx ha e
  · exact nx_112 hx ha e
  · exact nx_113 hx ha e
  · exact nx_114 hx ha e
  · exact nx_115 hx ha e
  · exact nx_116 hx ha e
  · exact nx_117 hx ha e
  · exact nx_118 hx ha e
  · exact nx_119 hx ha e
  · exact nx_120 hx ha e
  · exact nx_121 hx ha e
  · exact nx_122 hx ha e
  · exact nx_123 hx ha e
  · exact nx_124 hx ha e
  · exact nx_125 hx ha e
  · exact nx_126 hx ha e

/-- **The successor at the last carry load**: the next state is at the proxy fence, with the
loaded value in the last carry register. -/
theorem next_last (e : Event) :
    Thread.next L g ⟨ldSite 127, w, p, x⟩ e = ldNext0 e fun v =>
      ⟨.fenceProxy 1, w, p, valueEx x [(dstReg 127, v)]⟩ :=
  nx_127 e

/-- **The event at carry load `j`**: with the pointer `sptr g q` in the load's pointer slot,
`q` a multiple of four inside the window, the event is the read of the four bytes at `q` of
the shared window of the thread's own block. It is never undefined behaviour. -/
theorem ev_ld (hpre : Pre P L mem0) (hg : g < L.threads) {j : Nat} (hj : j < 128)
    (hat : (code L g).AtD ⟨ldSite j, w, p, x⟩ t)
    (hc : kernel.code[(ldSite j).pc]? = some ins)
    (hf : Fires (ldSite j).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hx : x (ptrReg j) = sptr g q) (h1 : q < 2 ^ 32) (h2 : q % 4 = 0) :
    ∃ bs, bs.length = 4 ∧
      e = ⟨(ldSite j).pc, .rd { loc := ⟨.shared, cta g, q⟩, size := 4 } bs⟩ := by
  interval_cases j
  · exact ev_0 hpre hg hat hc hf hx h1 h2
  · exact ev_1 hpre hg hat hc hf hx h1 h2
  · exact ev_2 hpre hg hat hc hf hx h1 h2
  · exact ev_3 hpre hg hat hc hf hx h1 h2
  · exact ev_4 hpre hg hat hc hf hx h1 h2
  · exact ev_5 hpre hg hat hc hf hx h1 h2
  · exact ev_6 hpre hg hat hc hf hx h1 h2
  · exact ev_7 hpre hg hat hc hf hx h1 h2
  · exact ev_8 hpre hg hat hc hf hx h1 h2
  · exact ev_9 hpre hg hat hc hf hx h1 h2
  · exact ev_10 hpre hg hat hc hf hx h1 h2
  · exact ev_11 hpre hg hat hc hf hx h1 h2
  · exact ev_12 hpre hg hat hc hf hx h1 h2
  · exact ev_13 hpre hg hat hc hf hx h1 h2
  · exact ev_14 hpre hg hat hc hf hx h1 h2
  · exact ev_15 hpre hg hat hc hf hx h1 h2
  · exact ev_16 hpre hg hat hc hf hx h1 h2
  · exact ev_17 hpre hg hat hc hf hx h1 h2
  · exact ev_18 hpre hg hat hc hf hx h1 h2
  · exact ev_19 hpre hg hat hc hf hx h1 h2
  · exact ev_20 hpre hg hat hc hf hx h1 h2
  · exact ev_21 hpre hg hat hc hf hx h1 h2
  · exact ev_22 hpre hg hat hc hf hx h1 h2
  · exact ev_23 hpre hg hat hc hf hx h1 h2
  · exact ev_24 hpre hg hat hc hf hx h1 h2
  · exact ev_25 hpre hg hat hc hf hx h1 h2
  · exact ev_26 hpre hg hat hc hf hx h1 h2
  · exact ev_27 hpre hg hat hc hf hx h1 h2
  · exact ev_28 hpre hg hat hc hf hx h1 h2
  · exact ev_29 hpre hg hat hc hf hx h1 h2
  · exact ev_30 hpre hg hat hc hf hx h1 h2
  · exact ev_31 hpre hg hat hc hf hx h1 h2
  · exact ev_32 hpre hg hat hc hf hx h1 h2
  · exact ev_33 hpre hg hat hc hf hx h1 h2
  · exact ev_34 hpre hg hat hc hf hx h1 h2
  · exact ev_35 hpre hg hat hc hf hx h1 h2
  · exact ev_36 hpre hg hat hc hf hx h1 h2
  · exact ev_37 hpre hg hat hc hf hx h1 h2
  · exact ev_38 hpre hg hat hc hf hx h1 h2
  · exact ev_39 hpre hg hat hc hf hx h1 h2
  · exact ev_40 hpre hg hat hc hf hx h1 h2
  · exact ev_41 hpre hg hat hc hf hx h1 h2
  · exact ev_42 hpre hg hat hc hf hx h1 h2
  · exact ev_43 hpre hg hat hc hf hx h1 h2
  · exact ev_44 hpre hg hat hc hf hx h1 h2
  · exact ev_45 hpre hg hat hc hf hx h1 h2
  · exact ev_46 hpre hg hat hc hf hx h1 h2
  · exact ev_47 hpre hg hat hc hf hx h1 h2
  · exact ev_48 hpre hg hat hc hf hx h1 h2
  · exact ev_49 hpre hg hat hc hf hx h1 h2
  · exact ev_50 hpre hg hat hc hf hx h1 h2
  · exact ev_51 hpre hg hat hc hf hx h1 h2
  · exact ev_52 hpre hg hat hc hf hx h1 h2
  · exact ev_53 hpre hg hat hc hf hx h1 h2
  · exact ev_54 hpre hg hat hc hf hx h1 h2
  · exact ev_55 hpre hg hat hc hf hx h1 h2
  · exact ev_56 hpre hg hat hc hf hx h1 h2
  · exact ev_57 hpre hg hat hc hf hx h1 h2
  · exact ev_58 hpre hg hat hc hf hx h1 h2
  · exact ev_59 hpre hg hat hc hf hx h1 h2
  · exact ev_60 hpre hg hat hc hf hx h1 h2
  · exact ev_61 hpre hg hat hc hf hx h1 h2
  · exact ev_62 hpre hg hat hc hf hx h1 h2
  · exact ev_63 hpre hg hat hc hf hx h1 h2
  · exact ev_64 hpre hg hat hc hf hx h1 h2
  · exact ev_65 hpre hg hat hc hf hx h1 h2
  · exact ev_66 hpre hg hat hc hf hx h1 h2
  · exact ev_67 hpre hg hat hc hf hx h1 h2
  · exact ev_68 hpre hg hat hc hf hx h1 h2
  · exact ev_69 hpre hg hat hc hf hx h1 h2
  · exact ev_70 hpre hg hat hc hf hx h1 h2
  · exact ev_71 hpre hg hat hc hf hx h1 h2
  · exact ev_72 hpre hg hat hc hf hx h1 h2
  · exact ev_73 hpre hg hat hc hf hx h1 h2
  · exact ev_74 hpre hg hat hc hf hx h1 h2
  · exact ev_75 hpre hg hat hc hf hx h1 h2
  · exact ev_76 hpre hg hat hc hf hx h1 h2
  · exact ev_77 hpre hg hat hc hf hx h1 h2
  · exact ev_78 hpre hg hat hc hf hx h1 h2
  · exact ev_79 hpre hg hat hc hf hx h1 h2
  · exact ev_80 hpre hg hat hc hf hx h1 h2
  · exact ev_81 hpre hg hat hc hf hx h1 h2
  · exact ev_82 hpre hg hat hc hf hx h1 h2
  · exact ev_83 hpre hg hat hc hf hx h1 h2
  · exact ev_84 hpre hg hat hc hf hx h1 h2
  · exact ev_85 hpre hg hat hc hf hx h1 h2
  · exact ev_86 hpre hg hat hc hf hx h1 h2
  · exact ev_87 hpre hg hat hc hf hx h1 h2
  · exact ev_88 hpre hg hat hc hf hx h1 h2
  · exact ev_89 hpre hg hat hc hf hx h1 h2
  · exact ev_90 hpre hg hat hc hf hx h1 h2
  · exact ev_91 hpre hg hat hc hf hx h1 h2
  · exact ev_92 hpre hg hat hc hf hx h1 h2
  · exact ev_93 hpre hg hat hc hf hx h1 h2
  · exact ev_94 hpre hg hat hc hf hx h1 h2
  · exact ev_95 hpre hg hat hc hf hx h1 h2
  · exact ev_96 hpre hg hat hc hf hx h1 h2
  · exact ev_97 hpre hg hat hc hf hx h1 h2
  · exact ev_98 hpre hg hat hc hf hx h1 h2
  · exact ev_99 hpre hg hat hc hf hx h1 h2
  · exact ev_100 hpre hg hat hc hf hx h1 h2
  · exact ev_101 hpre hg hat hc hf hx h1 h2
  · exact ev_102 hpre hg hat hc hf hx h1 h2
  · exact ev_103 hpre hg hat hc hf hx h1 h2
  · exact ev_104 hpre hg hat hc hf hx h1 h2
  · exact ev_105 hpre hg hat hc hf hx h1 h2
  · exact ev_106 hpre hg hat hc hf hx h1 h2
  · exact ev_107 hpre hg hat hc hf hx h1 h2
  · exact ev_108 hpre hg hat hc hf hx h1 h2
  · exact ev_109 hpre hg hat hc hf hx h1 h2
  · exact ev_110 hpre hg hat hc hf hx h1 h2
  · exact ev_111 hpre hg hat hc hf hx h1 h2
  · exact ev_112 hpre hg hat hc hf hx h1 h2
  · exact ev_113 hpre hg hat hc hf hx h1 h2
  · exact ev_114 hpre hg hat hc hf hx h1 h2
  · exact ev_115 hpre hg hat hc hf hx h1 h2
  · exact ev_116 hpre hg hat hc hf hx h1 h2
  · exact ev_117 hpre hg hat hc hf hx h1 h2
  · exact ev_118 hpre hg hat hc hf hx h1 h2
  · exact ev_119 hpre hg hat hc hf hx h1 h2
  · exact ev_120 hpre hg hat hc hf hx h1 h2
  · exact ev_121 hpre hg hat hc hf hx h1 h2
  · exact ev_122 hpre hg hat hc hf hx h1 h2
  · exact ev_123 hpre hg hat hc hf hx h1 h2
  · exact ev_124 hpre hg hat hc hf hx h1 h2
  · exact ev_125 hpre hg hat hc hf hx h1 h2
  · exact ev_126 hpre hg hat hc hf hx h1 h2
  · exact ev_127 hpre hg hat hc hf hx h1 h2

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end

section

public section

/-! # The events of the CarryLoad phase, in closed form

`Ev P g pos e`: what the event `e` fired at a state of position `pos` is.

* `ld j` (the generic `ld.b32 %r, [%rd]` at instruction `765 + 5 j`): a read of the four bytes
  at `ldAddr P g j`, the swizzled address of the thread's base pointer plus the constant of the
  load, in the shared window of the thread's own block. The address is a multiple of four
  inside the FP32 state buffer (`Lib.lean: ldAddr_frame`);
* `fence` (`fence.proxy.async.shared::cta` at instruction 1401): the proxy fence.

`barEv` is the event of the exit state (`bar.sync 0` at instruction 1402).

`ev_at`: the event fired at a state of the invariant is the position's; `ev_exit`: the event
fired at the exit state is `barEv`. All three kinds are exact: none of these events is
undefined behaviour (`Ev.noUb`), whatever the data. The bytes a load returns are not
constrained here; that they have a value is the data condition of `Trace.lean`.

`Ev.led`, `Ev.kind_cases`: an event of the phase is in no class of the startup's ledger, and
it is a read of shared memory or a proxy fence (for the count transport of `Links.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (g : Nat) : Pos → Event → Prop
  | .ld j, e => ∃ bs, bs.length = 4 ∧ e = ⟨765 + 5 * j.val,
      .rd { loc := ⟨.shared, cta g, ldAddr P g j.val⟩, size := 4 } bs⟩
  | .fence, e => e = ⟨1401, .fenceProxy (.async (some (.shared .cta))) none⟩

/-- **The event of the exit state**: the `bar.sync 0` of instruction 1402. -/
@[expose]
def barEv : Event := ⟨1402, .bar 0 none .sync⟩

/-- **The event of a state of the invariant is the position's.** -/
theorem ev_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P g pos e := by
  cases pos with
  | ld j =>
    obtain ⟨hcm, -, hp⟩ := h.pos
    obtain ⟨-, -, f3, f4, -⟩ := ldAddr_frame hpre hcm j.isLt
    obtain ⟨bs, hbs, rfl⟩ := ev_ld hpre hg j.isLt hat hc hf hp f4 f3
    exact ⟨bs, hbs, by rw [ldSite_pc j.val j.isLt]⟩
  | fence =>
    have hc' : kernel.code[1401]? = some ins := hc
    obtain rfl := Option.some.inj (hc'.symm.trans (by code_lookup))
    exact ev_fence hf

/-- **The event of the exit state** is the `bar.sync 0` of instruction 1402. -/
theorem ev_exit (hc : kernel.code[1402]? = some ins)
    (hf : Fires 1402 (eventTmpl Assumptions.all L g t ins.op) e o) : e = barEv := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact ev_bar0 hf

/-- An event of the phase is not undefined behaviour. -/
theorem Ev.noUb {pos : Pos} (h : Ev P g pos e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := h
    intro _ _ h'
    cases h'
  | fence =>
    obtain rfl := h
    intro _ _ h'
    cases h'

/-- An event of the phase is in no class of the startup's ledger. -/
theorem Ev.led {pos : Pos} (h : Ev P g pos e) : Startup.ledEv e = ⟨0, 0, 0, 0, 0, 0⟩ := by
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := h
    rfl
  | fence =>
    obtain rfl := h
    rfl

/-- **An event of the phase is a read of shared memory or a proxy fence.** -/
theorem Ev.kind_cases {pos : Pos} (h : Ev P g pos e) :
    (∃ a bs, e.kind = .rd a bs ∧ a.loc.space = .shared) ∨ ∃ px sc, e.kind = .fenceProxy px sc := by
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := h
    exact .inl ⟨_, bs, rfl, rfl⟩
  | fence =>
    obtain rfl := h
    exact .inr ⟨_, _, rfl⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end

section

public section

/-! # The reference invariant of the CarryLoad phase is kept: the steps

From the invariant at a position (`RefAt`), what the machine's successor is and that it
satisfies the invariant of the next position, or the exit condition:

* `st_ld`: at carry load `j`, the successor across the event is `ldNext0 e f` (the event is a
  read whose four bytes have a value `v`; the next state is `f v`), and every `f v` is at the
  next position (load `j + 1`, or the proxy fence after load 127) with its invariant. The
  pointer run behind the load always continues: its condition is that the address of the next
  load, before the swizzle, is inside the shared window (`Lib.lean: ldAddr_frame`). The loaded
  value `v` only goes to the carry register, about which the invariant says nothing.
* `st_fence`: the successor of the proxy fence is the exit state at `bar_5`.
* `st_bar`: the exit state's own successor (the transition of the barrier at 1402) is a state:
  the transition has no condition.

`keep_frame`: the registers of `Conversion.Keep` are words and predicates; a transition that
only rewrites opaque slots keeps them. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value} {e : Event}

/-- **The kept registers do not depend on the site and on the opaque slots**: a state with the
same word and predicate files has them. -/
theorem keep_frame {s s' : Site} {x x' : Nat → Value} (h : Keep P g ⟨s, w, p, x⟩) :
    Keep P g ⟨s', w, p, x'⟩ := by
  obtain ⟨⟨b1, b2, b3⟩, hf, hr, ⟨s1, s2, s3, s4⟩, he⟩ := h
  exact ⟨⟨b1, b2, b3⟩, hf, hr, ⟨s1, s2, s3, s4⟩, he⟩

/-- The state at the entry of the phase is at the first position of the thread's role: the
first carry load for a compute thread, the proxy fence for the others. -/
theorem entry_at {d : D} (h : Entry P g d) :
    ∃ pos, RefAt P g pos d ∧ done g pos = 0 := by
  by_cases hc : tid g < 128
  · refine ⟨.ld 0, ⟨?_, h.keep, hc, h.base hc, h.first hc⟩, rfl⟩
    have hs := h.site
    simp only [hc, ↓reduceIte] at hs
    exact hs
  · refine ⟨.fence, ⟨?_, h.keep, trivial⟩, ?_⟩
    · have hs := h.site
      simp only [hc, ↓reduceIte] at hs
      exact hs
    · simp only [done, hc, ↓reduceIte]

/-- **A step from carry load `j`**: the machine's successor is `ldNext0 e f`, and for every
loaded value `v` the state `f v` is at the next position, which has `j + 1` events of the
phase before it. -/
theorem st_ld (hpre : Pre P L mem0) (j : Fin 128)
    (h : RefAt P g (.ld j) ⟨(Pos.ld j).site, w, p, x⟩) (e : Event) :
    ∃ f : Value → D, Thread.next L g ⟨(Pos.ld j).site, w, p, x⟩ e = ldNext0 e f ∧
      ∀ v, ∃ pos', RefAt P g pos' (f v) ∧ done g pos' = j.val + 1 := by
  obtain ⟨-, hk, hc, hb, hp⟩ := h
  by_cases hj : j.val < 127
  · have hj1 : j.val + 1 < 128 := by omega
    have hfr := (ldAddr_frame hpre hc hj1).2.2.2.2
    refine ⟨_, next_ld hj hb hfr e, fun v =>
      ⟨.ld ⟨j.val + 1, hj1⟩, ⟨rfl, keep_frame hk, hc, ?_, ?_⟩, rfl⟩⟩
    · exact (two_ne (dst_ne_base j.isLt).symm (ptr_ne_base _).symm).trans hb
    · exact one_eq _ _ _
  · have hj' : j.val = 127 := by omega
    have hs : (Pos.ld j).site = ldSite 127 := by
      show ldSite j.val = ldSite 127
      rw [hj']
    rw [hs]
    refine ⟨_, next_last e, fun v => ⟨.fence, ⟨rfl, keep_frame hk, trivial⟩, ?_⟩⟩
    simp only [done, hc, ↓reduceIte, hj']

/-- **The step from the proxy fence**: the successor is the exit state at `bar_5`. -/
theorem st_fence (h : RefAt P g .fence ⟨.fenceProxy 1, w, p, x⟩) :
    Thread.next L g ⟨.fenceProxy 1, w, p, x⟩ e = some (some ⟨.bar 5, w, p, x⟩) ∧
      Exit P g ⟨.bar 5, w, p, x⟩ :=
  ⟨Thread.next_fenceProxy_1 w p x e, keep_frame h.keep, rfl⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end

public section

/-! # The reference invariant of the CarryLoad phase along every thread

`carry_inv`: in a consistent execution, for a launched thread whose Conversion phase ended
before its event `k0` (`In`: the Conversion's exit condition at `k0`), the state of the
thread's machine before each later event `k` satisfies the invariant of the CarryLoad phase
(`Inv P X g k0 k`: a position, its registers and pointer slots, the ledger, and `k = k0 +` the
number of events of the position), or the thread has left the phase (`Left`: the exit
condition `Out` held at event `k0 + len g`, at the state before the `bar.sync 0` of
instruction 1402).

`event_at`: the event at a state of the invariant is the closed-form event of its position
(`Ev`); it is never undefined behaviour (`carry_noUb`).

`carry_ok`: at a state of the invariant, under the **data condition** of the event (`DataOk`:
the four bytes that a carry load reads have a value), the machine's successor is a state: the
thread is not dead and the machine does not give up. The data condition is what the value
layer owes (the bytes are those of a binary32 payload of the initial state). Everything else
is proved here: the address of every load is in range and aligned, and every pointer run
continues.

`exit_event`, `exit_next`: at the exit state the event is the `bar.sync 0` of instruction 1402
and the successor is a state, with no condition.

Hypotheses: the precondition `Pre`, consistency, the thread is launched. The soundness of the
machine is `Thread.sound`; tracking is not assumed.

The file ends with the phase in the form of `Ref/Chain.lean` (`phase`, `traces`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The data condition of the event `e`** at a state of the phase: when it is a read (a carry
load), its bytes have a value. The value layer proves it; the reference layer needs it only to
say that the thread goes on. -/
@[expose]
def DataOk (e : Event) : Prop :=
  ∀ a bs, e.kind = .rd a bs → ∃ v, ldVal .same 32 bs = .ok v

/-- One more event in the startup's ledger of a prefix. -/
theorem ledOf_succ {k : Nat} (he : X.get (g, k) = some e) :
    Startup.ledOf ((X.tr g).take (k + 1)) =
      Startup.ledOf ((X.tr g).take k) + Startup.ledEv e := by
  simp only [Startup.ledOf, Startup.ledEv, Startup.Led.add_def, count_snoc _ he]

/-- An event of the phase leaves the ledger as it is. -/
theorem led_keep {k : Nat} {pos : Pos} (he : X.get (g, k) = some e) (hev : Ev P g pos e)
    (hl : Startup.ledOf ((X.tr g).take k) = ledExit g) :
    Startup.ledOf ((X.tr g).take (k + 1)) = ledExit g := by
  rw [ledOf_succ he, hl, hev.led]
  rfl

/-! ### One step -/

/-- **The successor of a position**: the next state is at a position with one more event of
the phase before it, or it is the exit state and the position was the proxy fence. -/
theorem good_at (hpre : Pre P L mem0) (pos : Pos) {d' : D}
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩)
    (hn : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d')) :
    (∃ pos', RefAt P g pos' d' ∧ done g pos' = done g pos + 1) ∨
      (Exit P g d' ∧ pos = .fence) := by
  cases pos with
  | ld j =>
    obtain ⟨f, hnx, hf⟩ := st_ld hpre j h e
    rw [hnx] at hn
    obtain ⟨a, bs, v, -, -, rfl⟩ := ldNext0_some hn
    exact .inl (hf v)
  | fence =>
    obtain ⟨hnx, hE⟩ := st_fence (L := L) (e := e) h
    have hn' := hnx.symm.trans hn
    obtain rfl := Option.some.inj (Option.some.inj hn')
    exact .inr ⟨hE, rfl⟩

/-- **Under the data condition the successor is a state.** -/
theorem ok_at (hpre : Pre P L mem0) (pos : Pos) (h : RefAt P g pos ⟨pos.site, w, p, x⟩)
    (hev : Ev P g pos e) (hdata : DataOk e) :
    ∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d') := by
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨v, hv⟩ := hdata _ bs rfl
    obtain ⟨f, hnx, -⟩ := st_ld (L := L) hpre j h
      ⟨765 + 5 * j.val, .rd { loc := ⟨.shared, cta g, ldAddr P g j.val⟩, size := 4 } bs⟩
    exact ⟨f v, hnx.trans (ldNext0_ok rfl hv)⟩
  | fence => exact ⟨_, (st_fence (L := L) (e := e) h).1⟩

/-! ### Along the trace -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hg

/-- The step of the phase's induction. -/
theorem inv_step {k0 k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hI : Inv P X g k0 k s) (hat : (code L g).AtD s t)
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hn : Thread.next L g s e = some (some s')) :
    Inv P X g k0 (k + 1) s' ∨ (k + 1 = k0 + len g ∧ Out P X g (k + 1) s') := by
  obtain ⟨pos, hr, hl, hd⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  have hev := ev_at hpre hg pos hr hat hc hf
  have hled := led_keep he hev hl
  rcases good_at hpre pos hr hn with ⟨pos', h1, h2⟩ | ⟨h1, rfl⟩
  · exact .inl ⟨pos', h1, hled, by omega⟩
  · have hfe : e = ⟨1401, .fenceProxy (.async (some (.shared .cta))) none⟩ := hev
    refine .inr ⟨?_, h1, hled, Nat.succ_pos k, ?_⟩
    · simp only [done, len] at hd ⊢
      split_ifs at hd ⊢ <;> omega
    · rw [Nat.add_sub_cancel, he, hfe]

include hX

/-- **The reference invariant of the CarryLoad phase**: for a thread that entered the phase
before its event `k0`, the state of its machine before each later event `k` is at a position of
the phase with the position's registers, ledger and event count, or the thread has left the
phase through its exit, which it reached before its event `k0 + len g`. -/
theorem carry_inv {k0 : Nat} {s0 : D}
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    {k : Nat} {s : D} (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k0 k s ∨ Left P X g L k0 k := by
  obtain ⟨pos0, hr0, hd0⟩ := entry_at hin.1
  have h0 : Inv P X g k0 k0 s0 := ⟨pos0, hr0, hin.2, by omega⟩
  rcases phase_inv_from (C := code L) (fun g hg => Thread.sound hpre hg) hX hσ0
      (fun k s => Inv P X g k0 k s) (fun k s => k = k0 + len g ∧ Out P X g k s) h0
      (fun k e s s' t ins o _ he _ hI hat hc hf _ hn => inv_step hpre hg he hI hat hc hf hn)
      k s hk0 hk hσ with h | ⟨j, -, hj, s1, h1, rfl, h2⟩
  · exact .inl h
  · exact .inr ⟨hj, s1, h1, h2⟩

/-- **An event at a state of the invariant** is the closed-form event of the state's position,
which has `k - k0` events of the phase before it. -/
theorem event_at {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∃ pos, RefAt P g pos s ∧ Ev P g pos e ∧ k = k0 + done g pos := by
  obtain ⟨pos, hr, -, hd⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact ⟨pos, hr, ev_at hpre hg pos hr hat hc hf, hd⟩

/-- **No event of the phase is undefined behaviour**, whatever the data. -/
theorem carry_noUb {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨pos, -, hev, -⟩ := event_at hpre hX hg he hσ hI
  exact hev.noUb

/-- **Under the data condition the thread goes on** from a state of the invariant: the event
is not undefined behaviour and the machine's successor is a state. -/
theorem carry_ok {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hdata : DataOk e) :
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧ ∃ s', Thread.next L g s e = some (some s') := by
  obtain ⟨pos, hr, hev, -⟩ := event_at hpre hX hg he hσ hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  exact ⟨hev.noUb, ok_at hpre pos hr hev hdata⟩

/-- **One step from a state of the invariant**: when the machine's successor is a state, it
is a state of the invariant, or it is the exit state reached at event `k0 + len g`. -/
theorem inv_next {k0 k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hn : Thread.next L g s e = some (some s')) :
    Inv P X g k0 (k + 1) s' ∨ (k + 1 = k0 + len g ∧ Out P X g (k + 1) s') := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact inv_step hpre hg he hI hat hc hf hn

omit hg in
/-- **The event at the exit state** is the `bar.sync 0` of instruction 1402. -/
theorem exit_event {k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ho : Exit P g s) : e = barEv := by
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = .bar 5 := ho.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact ev_exit hc hf

end

/-! ### The phase, for the chain of the run -/

/-- **The CarryLoad phase of thread `g`** in the form of `Ref/Chain.lean`: the entry is the
exit of the Conversion phase; the exit (the state at `bar_5`, before its event) is reached
exactly `len g` events after the entry. -/
theorem traces (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) : (phase P L X g).Traces X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases carry_inv hpre hX hg (Ref.at_iff.mp h0) hin hk0 hk
      (Ref.at_iff.mp hs) with h | ⟨hj, s1, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨k0 + len g, s1, Nat.le_add_right _ _, hj, Ref.at_iff.mpr h1, rfl, h2⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end

end

section

public section

/-! # The value layer's contract for the carry loads

`Proof/Values/Ends/Contract.lean: CarryRef L X` is what the value layer takes from this phase:

* `load`: the event at the `j`-th carry-load site (`Values.Ends.carrySite j`, `j < 128`) of a
  compute thread is a read of four bytes at the swizzled address of the thread's base pointer
  (`shared_mem + 4 * laneOff tid`) plus the constant of the instruction
  (`Values.Ends.carryConst j`), with at most five `bar.sync 0` before it;
* `first`: a compute thread at the `j`-th of these sites (`j ≤ 128`; the 128th is the proxy
  fence after the loads) before its event `k` was at the first of them before its event
  `k - j`: the loads and the fence are consecutive events.

This file proves both fields for the followed states of the phase:

* `carry_load`: field `load` at a state of the invariant (`Inv P X g k1 k d`);
* `carry_first`: field `first` at a state of the invariant, given the entry state at `k1`;
* `carryRef_of`: the structure `CarryRef L X`, from the one fact that the chain of the phases
  supplies: a followed state of a compute thread at a carry site (a load site `load_31` to
  `load_158`, or the fence `fenceProxy_1`) is a state of the CarryLoad phase (`AtCarry`).

The value layer's vocabulary is this phase's: `carrySite` is `ldSite` (`ldSite_eq`),
`carryConst j` is the generated constant `kOf j` (`kOf_carryConst`, both tables come from the
same instructions), `swzAddr` is `Conversion.swzN`, and the base pointer
`L.sharedBase + 4 * laneOff (g % L.block)` is `Conversion.carryBase P g` (`ldAddr_eq`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion (swzN carryBase)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (carrySite carryConst laneOff swzAddr CarryRef)
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before)

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- The site of a carry load, in the value layer's name. -/
theorem ldSite_eq (j : Nat) : ldSite j = carrySite j := rfl

/-- The constants of this phase's table are the value layer's. -/
theorem kOf_carryConst : ∀ j < 128, kOf j = carryConst j := by decide +kernel

/-- **The address of carry load `j`, in the value layer's terms**: the swizzled address of
`shared_mem + 4 * laneOff tid` plus the constant of the load. -/
theorem ldAddr_eq (hpre : Pre P L mem0) {j : Nat} (hj : j < 128) :
    ldAddr P g j = swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j) := by
  have hb : L.sharedBase + 4 * laneOff (g % L.block) = carryBase P g := by
    rw [hpre.sharedBase, block_mod hpre]
    unfold laneOff carryBase warp lane tid
    omega
  rw [hb, ← kOf_carryConst j hj]
  rfl

/-- **The number of events of the phase before a state of the invariant at the carry site
`j`** (`j ≤ 128`) of a compute thread is `j`. -/
theorem done_of_site {pos : Pos} {d : D} {j : Nat} (hr : RefAt P g pos d) (hc : tid g < 128)
    (hj : j ≤ 128) (hs : d.site = carrySite j) : done g pos = j := by
  have hs' : pos.site = ldSite j := hr.site.symm.trans hs
  cases pos with
  | ld j' =>
    rcases Nat.lt_or_ge j 128 with hlt | hge
    · exact ldSite_inj j'.isLt hlt hs'
    · obtain rfl : j = 128 := by omega
      exact absurd hs' (ldSite_ne_fence j'.isLt)
  | fence =>
    rcases Nat.lt_or_ge j 128 with hlt | hge
    · exact absurd hs'.symm (ldSite_ne_fence hlt)
    · simp only [done, hc, ↓reduceIte]
      omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **`CarryRef.load` at a state of the invariant**: the event at the `j`-th carry-load site
is a read of the four bytes at the swizzled address of the thread's base pointer plus the
constant of the load, in the thread's own block, with five `bar.sync 0` before it. -/
theorem carry_load {k1 k : Nat} {d : D} (j : Fin 128)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) (hI : Inv P X g k1 k d)
    (hs : d.site = carrySite j.val) (he : X.get (g, k) = some e) :
    ∃ a bs, e = ⟨d.site.pc, .rd a bs⟩ ∧ a.size = 4 ∧
      a.loc = ⟨.shared, g / L.block,
        swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j.val)⟩ ∧
      bar0Before X (g, k) ≤ 5 := by
  obtain ⟨pos, hr, hev, -⟩ := event_at hpre hX hg he hσ hI
  have hbar : bar0Before X (g, k) = 5 := by
    obtain ⟨_, -, hl, -⟩ := hI
    exact congrArg Startup.Led.bars hl
  cases pos with
  | ld j' =>
    obtain rfl : j' = j := Fin.ext (ldSite_inj j'.isLt j.isLt (hr.site.symm.trans hs))
    obtain ⟨bs, -, rfl⟩ := hev
    refine ⟨{ loc := ⟨.shared, cta g, ldAddr P g j'.val⟩, size := 4 }, bs, ?_, rfl, ?_,
      by omega⟩
    · rw [hr.site]
      show _ = Event.mk (ldSite j'.val).pc _
      rw [ldSite_pc j'.val j'.isLt]
    · show Loc.mk .shared (cta g) (ldAddr P g j'.val) = _
      rw [ldAddr_eq hpre j'.isLt, block_div hpre]
  | fence =>
    exact absurd (hr.site.symm.trans hs).symm (ldSite_ne_fence j.isLt)

omit hpre hX hg in
/-- **`CarryRef.first` at a state of the invariant**: a compute thread at the carry site `j`
before its event `k` entered the phase `j` events earlier, at the first carry load. -/
theorem carry_first {k1 k j : Nat} {s1 d : D} (hc : tid g < 128) (hj : j ≤ 128)
    (hσ1 : Frame.stateAt (code L) X g k1 = some (some s1)) (hin : In P X g k1 s1)
    (hI : Inv P X g k1 k d) (hs : d.site = carrySite j) :
    j ≤ k ∧ ∃ d0, Frame.stateAt (code L) X g (k - j) = some (some d0) ∧
      d0.site = carrySite 0 := by
  obtain ⟨pos, hr, -, hd⟩ := hI
  have hdone := done_of_site hr hc hj hs
  have hk : k - j = k1 := by omega
  refine ⟨by omega, s1, by rw [hk]; exact hσ1, ?_⟩
  have h0 := hin.1.site
  simp only [hc, ↓reduceIte] at h0
  exact h0

end

/-- **A followed state of a compute thread at a carry site is a state of the CarryLoad
phase**: the thread is launched, it entered the phase at an event `k1` (a followed state with
the entry condition), and the state has the invariant. The chain of the phases proves it
(`Ref/Assembly`): a state at one of these sites is in no other phase. -/
@[expose]
def AtCarry (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k d j, j ≤ 128 → g % L.block < 128 → Frame.stateAt (code L) X g k = some (some d) →
    d.site = carrySite j →
    g < L.threads ∧ ∃ k1 s1, Frame.stateAt (code L) X g k1 = some (some s1) ∧
      In P X g k1 s1 ∧ Inv P X g k1 k d

/-- **The value layer's contract `CarryRef`**, from the invariant of the phase and the fact
that the carry sites are reached only inside it. -/
theorem carryRef_of (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hat : AtCarry P L X) : CarryRef L X where
  load := by
    intro g k d e j hc hσ hs he
    obtain ⟨hg, k1, s1, -, -, hI⟩ := hat g k d j.val (by omega) hc hσ hs
    exact carry_load hpre hX hg j hσ hI hs he
  first := by
    intro g k d j hc hj hk hσ hs
    obtain ⟨hg, k1, s1, hσ1, hin, hI⟩ := hat g k d j hj hc hσ hs
    exact carry_first (by rw [← block_mod hpre]; exact hc) hj hσ1 hin hI hs

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end

section

public section

/-! # The links of the CarryLoad phase: from the Conversion phase, into the three tile loops

**Into the phase.** The entry condition is the Conversion's exit condition
(`in_of_conversion`: the link is the identity).

**Out of the phase.** The exit state at `bar_5` (instruction 1402, before its event) is the
entry of the tile loop of the thread's role: `Compute.In` for a compute thread (thread index
below 128), `Producer.Entered` for a thread of the load warp, `Store.In` for a thread of the
store warp. The registers of the three entry conditions are among the registers that no code
from the startup's exit to 1402 writes (`Conversion.Keep`), so that half is immediate
(`compute_entry`, `producer_entry`, `store_entry`).

The ledgers of the three entries count classes of events that the ledger of the startup,
Conversion and CarryLoad phases (`Startup.Led`, counts by kind) does not have: successful
polls, arrivals and tensor loads *per mbarrier*, and the named barrier, matrix events, tensor
stores, group commits, group waits and writes of global memory, of which there are none
before the tile loops. These counts are known at the **first exit of the startup phase**
(`Startup.FirstOut`, `Startup/Counts.lean`) and do not change afterwards up to `bar_5`,
because every event of the Conversion and CarryLoad phases is a proxy fence, a read or a
write of shared memory, a `bar.sync 0`, or (a conversion store whose value does not convert)
undefined behaviour (`Quiet`, `quiet_event`); none of these is in any of the classes.

So the links take the history of the thread as a hypothesis:

* `Entered P L X g j0 k1`: the thread left the startup phase for the first time at its event
  `j0`, and `k1 = j0 + Conversion.len g` is a followed state with the Conversion's exit
  condition (the entry of the CarryLoad phase). This is what the chain of the phases
  (`Ref/Chain.lean`, with the startup phase taken at its first exit) knows when the CarryLoad
  phase is entered; `entered_of` builds it from the chain's facts.
* `count_keep`: the count of a class without `Quiet` events is, at every followed state from
  `j0` to the exit of the CarryLoad phase, its count at `j0`.
* `Carried P L X g k`: the values of the counts at such a state (`carried`).
* `compute_in`, `producer_entered`, `store_in`: the three entry conditions at the exit state.

Hypotheses everywhere: the precondition `Pre`, consistency, the thread is launched. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar)

noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **The exit of the Conversion phase is the entry of the CarryLoad phase** (the link of the
two phases in the chain): the two conditions are the same statement. -/
theorem in_of_conversion {k0 j : Nat} {s1 : D}
    (h : (Conversion.phase P L X g).Out k0 j s1) : (phase P L X g).In j s1 := h.2

/-! ### The events between the startup's exit and `bar_5` -/

/-- **An event of the Conversion or the CarryLoad phase**, by kind: a proxy fence, a read of
shared memory, a write of shared memory, undefined behaviour (a conversion store whose value
does not convert to 16 bits; the value layer excludes it), or `bar.sync 0`. -/
@[expose]
def Quiet (e : Event) : Prop :=
  (∃ px sc, e.kind = .fenceProxy px sc) ∨ (∃ a bs, e.kind = .rd a bs ∧ a.loc.space = .shared) ∨
    (∃ a bs, e.kind = .wr a bs ∧ a.loc.space = .shared) ∨ (∃ f, e.kind = .ub f) ∨
    e.kind = .bar 0 none .sync

/-- **The thread entered the CarryLoad phase at its event `k1`, having left the startup phase
for the first time at its event `j0`**: `j0` is the first exit of the startup phase, `k1` is
`Conversion.len g` events later, and the state before event `k1` is followed and satisfies the
entry condition of the CarryLoad phase (the Conversion's exit condition). -/
structure Entered (P : Params) (L : Launch) (X : Execution) (g j0 k1 : Nat) : Prop where
  first : Startup.FirstOut P L X g j0
  conv : k1 = j0 + Conversion.len g
  state : ∃ s1, Frame.stateAt (code L) X g k1 = some (some s1) ∧ In P X g k1 s1

/-- `Entered` from the facts of the chain of the phases: the first exit of the startup phase
at `j0`, and the exit of the Conversion phase (entered at `j0`) at a followed state `k1`. -/
theorem entered_of {j0 k1 : Nat} {s1 : D} (h0 : Startup.FirstOut P L X g j0)
    (hσ1 : Frame.stateAt (code L) X g k1 = some (some s1))
    (h1 : (Conversion.phase P L X g).Out j0 k1 s1) : Entered P L X g j0 k1 :=
  ⟨h0, h1.1, s1, hσ1, h1.2⟩

theorem Entered.le {j0 k1 : Nat} (h : Entered P L X g j0 k1) : j0 ≤ k1 := by
  have := h.conv
  omega

/-- `quiet_cls [defs]`: an event of the two phases is not in a class defined by a `match` on
the kind (`defs`: the definitions to unfold). -/
syntax "quiet_cls" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| quiet_cls) => `(tactic| quiet_cls [])
  | `(tactic| quiet_cls [$ls,*]) => `(tactic| (
      rintro ⟨pc, kd⟩ (⟨_, _, h⟩ | ⟨_, _, h, hs⟩ | ⟨_, _, h, hs⟩ | ⟨_, h⟩ | h) <;>
      (simp only at h
       subst h
       first | rfl | simp [hs, $ls,*])))

theorem Quiet.named : ∀ e, Quiet e → Execution.isBarId 8 e = false := by quiet_cls

theorem Quiet.otherBar :
    ∀ e, Quiet e → (Execution.isBar e && !Execution.isBarId 0 e) = false := by quiet_cls

theorem Quiet.matrix : ∀ e, Quiet e → isMatrix e = false := by quiet_cls

theorem Quiet.coll : ∀ e, Quiet e → V5.Progress.isWarpColl e = false := by quiet_cls

theorem Quiet.okPoll (m : Loc) : ∀ e, Quiet e → okPoll m e = false := by
  quiet_cls [okPoll, sourceWaitSuccess]

theorem Quiet.arrivesOn (m : Loc) : ∀ e, Quiet e → arrivesOn m e = false := by
  quiet_cls [arrivesOn, sourceArrive]

theorem Quiet.issuesTo (m : Loc) : ∀ e, Quiet e → issuesTo m e = false := by
  quiet_cls [issuesTo]

theorem Quiet.tstore : ∀ e, Quiet e → Store.isTStore e = false := by quiet_cls

theorem Quiet.commit : ∀ e, Quiet e → Store.isCommit e = false := by quiet_cls

theorem Quiet.bwait : ∀ e, Quiet e → Store.isBWait e = false := by quiet_cls

theorem Quiet.gwrite : ∀ e, Quiet e → Store.isGWrite e = false := by
  quiet_cls [Store.isGWrite]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 k1 : Nat} (hen : Entered P L X g j0 k1)
include hpre hX hg hen

/-- **Every event from the startup's first exit to the exit of the CarryLoad phase is quiet**:
the state before it is a state of the Conversion phase (before `k1`) or of the CarryLoad phase
(from `k1` on), and the closed-form event of each position is of one of the five kinds. -/
theorem quiet_event {i : Nat} {si : D} (hσi : Frame.stateAt (code L) X g i = some (some si))
    (he : X.get (g, i) = some e) (hlo : j0 ≤ i) (hhi : i < k1 + len g) : Quiet e := by
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s0, hσ0, ho0, -⟩ := hen.first
  obtain ⟨s1, hσ1, hin1⟩ := hen.state
  have hconv := hen.conv
  by_cases hi : i < k1
  · rcases Conversion.conversion_inv hpre hX hg hσ0 ho0 hlo hil hσi with hI | ⟨hle, -⟩
    · obtain ⟨pos, hr, -⟩ := hI
      obtain ⟨site, w, p, x⟩ := si
      obtain rfl : site = pos.site := hr.site
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
        Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσi
      have hev := Conversion.ev_at hpre hg pos hr hat hc hf
      cases pos with
      | fence =>
        obtain rfl : e = _ := hev
        exact .inl ⟨_, _, rfl⟩
      | ld j u =>
        obtain ⟨bs, -, rfl⟩ := hev
        exact .inr (.inl ⟨_, bs, rfl, rfl⟩)
      | st j u =>
        rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
        · exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨f, rfl⟩)))
      | bar j =>
        obtain rfl : e = _ := hev
        exact .inr (.inr (.inr (.inr rfl)))
    · omega
  · rcases carry_inv hpre hX hg hσ1 hin1 (by omega) hil hσi with hI | ⟨hle, -⟩
    · obtain ⟨pos, -, hev, -⟩ := event_at hpre hX hg he hσi hI
      rcases hev.kind_cases with h | h
      · exact .inr (.inl h)
      · exact .inl h
    · omega

/-- **Count transport from the startup's first exit to `bar_5`**: the count of a class without
quiet events is, at a followed state `k` between the first exit `j0` and the exit of the
CarryLoad phase, its count at `j0`. -/
theorem count_keep (c : Event → Bool) (hc : ∀ e, Quiet e → c e = false) {k : Nat} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hj : j0 ≤ k) (hk : k ≤ k1 + len g) :
    ((X.tr g).take k).countP c = ((X.tr g).take j0).countP c :=
  countP_take_eq c hj fun i e h1 h2 he => by
    obtain ⟨si, hσi⟩ := followed_of_le hσ (show i ≤ k by omega)
    exact hc e (quiet_event hpre hX hg hen hσi he h1 (by omega))

end

/-! ### The counts at a state of the phase and at its exit -/

/-- **The counts that the tile loops need and that the phases before them do not change**,
over the first `k` events of thread `g`: no named barrier (so every barrier arrival is a
`bar.sync 0`), no matrix event, no tensor store, no group commit, no group wait, no write of
global memory; and per mbarrier `b` of the thread's block: one successful poll of the state
mbarrier and none of the others; in the load leader (thread 128 of its block) one arrival on
the state mbarrier and 16 tensor loads completing on it, and none of either on the other
mbarriers or in the other threads. -/
structure Carried (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop where
  named : ((X.tr g).take k).countP (Execution.isBarId 8) = 0
  bars : ((X.tr g).take k).countP Execution.isBar =
    ((X.tr g).take k).countP (Execution.isBarId 0)
  matrix : ((X.tr g).take k).countP isMatrix = 0
  tstore : ((X.tr g).take k).countP Store.isTStore = 0
  commit : ((X.tr g).take k).countP Store.isCommit = 0
  bwait : ((X.tr g).take k).countP Store.isBWait = 0
  gwrite : ((X.tr g).take k).countP Store.isGWrite = 0
  polls : ∀ b : Bar, okPolls (b.loc L (g / L.block)) ((X.tr g).take k) =
    if b = .state then 1 else 0
  arrs : ∀ b : Bar, arrivals (b.loc L (g / L.block)) ((X.tr g).take k) =
    if b = .state ∧ tid g = 128 then 1 else 0
  issues : ∀ b : Bar, ((X.tr g).take k).countP (issuesTo (b.loc L (g / L.block))) =
    if b = .state ∧ tid g = 128 then 16 else 0

/-- The thread has polled the state mbarrier of its block successfully. -/
theorem Carried.polled {k : Nat} (h : Carried P L X g k) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) := by
  rw [h.polls .state]
  simp

/-- A class that holds of an event only if a narrower class does has the narrower count. -/
theorem countP_eq_of_none {c1 c2 c3 : Event → Bool} {es : List Event}
    (h0 : es.countP c3 = 0) (h : ∀ x, c1 x = c2 x ∨ c3 x = true) :
    es.countP c1 = es.countP c2 := by
  refine List.countP_congr fun x hx => ?_
  rcases h x with h1 | h1
  · rw [h1]
  · have := List.countP_eq_zero.mp h0 x hx
    exact absurd h1 this

/-- A barrier arrival is a `bar.sync 0`, or a barrier arrival that is none. -/
theorem bar_split (x : Event) : Execution.isBar x = Execution.isBarId 0 x ∨
    (Execution.isBar x && !Execution.isBarId 0 x) = true := by
  cases h : Execution.isBarId 0 x
  · cases h' : Execution.isBar x
    · exact .inl rfl
    · exact .inr rfl
  · left
    obtain ⟨pc, kd⟩ := x
    cases kd <;> first | rfl | cases h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 k1 : Nat} (hen : Entered P L X g j0 k1)
include hpre hX hg hen

/-- **The counts at a followed state of the CarryLoad phase or at its exit** are those of the
startup's first exit. -/
theorem carried {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hj : j0 ≤ k) (hk : k ≤ k1 + len g) : Carried P L X g k := by
  have hf := hen.first
  obtain ⟨s0, hσ0, ho0, -⟩ := id hf
  have keep := fun c hc => count_keep hpre hX hg hen c hc hσ hj hk
  have hbar := fun b => Startup.out_bar_counts hpre hX hg hσ0 ho0 b
  have kz : ∀ c : Event → Bool, (∀ e, Quiet e → c e = false) →
      (∀ e, Startup.phaseKind e.kind = true → c e = false) →
      ((X.tr g).take k).countP c = 0 := fun c h1 h2 =>
    (keep c h1).trans (Startup.first_kind_zero hpre hX hg hf c h2)
  have hother : ((X.tr g).take k).countP
      (fun e => Execution.isBar e && !Execution.isBarId 0 e) = 0 := by
    rw [keep _ Quiet.otherBar]
    refine Startup.first_count_zero hpre hX hg hf _ fun pos e hev => ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Startup.Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      rfl
    · obtain ⟨v, ok, rfl⟩ := hev
      rfl
    · subst hev
      rfl
    · subst hev
      rfl
    · subst hev
      rfl
    · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
      rfl
    · subst hev
      rfl
    · subst hev
      rfl
    · obtain ⟨ok, rfl⟩ := hev
      rfl
  refine ⟨?_, countP_eq_of_none hother bar_split, ?_, ?_, ?_, ?_, ?_, fun b => ?_, fun b => ?_,
    fun b => ?_⟩
  · exact (keep _ Quiet.named).trans (Startup.first_named_zero hpre hX hg hf)
  · exact (keep _ Quiet.matrix).trans (Startup.first_matrix_zero hpre hX hg hf)
  · refine kz _ Quiet.tstore ?_
    rintro ⟨pc, kd⟩ h
    cases kd <;> first | rfl | cases h
  · refine kz _ Quiet.commit ?_
    rintro ⟨pc, kd⟩ h
    cases kd <;> first | rfl | cases h
  · refine kz _ Quiet.bwait ?_
    rintro ⟨pc, kd⟩ h
    cases kd <;> first | rfl | cases h
  · refine kz _ Quiet.gwrite ?_
    rintro ⟨pc, kd⟩ h
    cases kd <;> first | rfl | cases h
  · exact (keep _ (Quiet.okPoll _)).trans (hbar b).1
  · exact (keep _ (Quiet.arrivesOn _)).trans (hbar b).2.1
  · exact (keep _ (Quiet.issuesTo _)).trans (hbar b).2.2

/-- **The shuffles and elections of a thread at a followed state of the CarryLoad phase or at
its exit** are those of the startup's first exit: the two phases after it make none. -/
theorem coll_keep {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hj : j0 ≤ k) (hk : k ≤ k1 + len g) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      ((X.tr g).take j0).countP V5.Progress.isWarpColl :=
  count_keep hpre hX hg hen _ Quiet.coll hσ hj hk

end

/-! ### The registers of the three entries -/

/-- The entry registers of the Compute phase, from the kept registers at `bar_5`. -/
theorem compute_entry {d : D} (hc : tid g < 128) (h : Exit P g d) : Compute.Entry P g d := by
  obtain ⟨⟨hb, hf, hr, ⟨s1, s2, s3, s4⟩, he⟩, hs⟩ := h
  simp only [Startup.Flags, Startup.flagsOf, Startup.roleFlags, hc, ↓reduceIte,
    Prod.mk.injEq] at hf
  exact ⟨hs, hc, hb.tid, hf.1, hf.2.1, hf.2.2.1, s1, s2, s4, he⟩

/-- The entry registers of the Producer phase, from the kept registers at `bar_5`. -/
theorem producer_entry {d : D} (hw : warp g = 4) (h : Exit P g d) : Producer.Entry P g d :=
  Producer.entry_of_startup hw h.site h.keep.base.tid h.keep.flags h.keep.scan h.keep.elected

/-- The entry registers of the Store phase, from the kept registers at `bar_5`. -/
theorem store_entry {d : D} (hw : warp g = 5) (h : Exit P g d) : Store.Entry P g d := by
  obtain ⟨⟨hb, hf, hr, ⟨s1, s2, s3, s4⟩, he⟩, hs⟩ := h
  exact ⟨hs, hw, hb.tid, s1, s2, hr, he, s4⟩

/-! ### The three entry conditions at `bar_5` -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 k1 : Nat} (hen : Entered P L X g j0 k1)
include hpre hX hg hen

/-- **The exit of the CarryLoad phase is the entry of the Compute phase**, for a compute
thread: the state at `bar_5` with the entry registers, five `bar.sync 0`, one successful poll
of the state mbarrier and no other event of the classes of the Compute phase's ledger. -/
theorem compute_in (hc : tid g < 128) {k2 : Nat} {s2 : D}
    (hσ2 : Frame.stateAt (code L) X g k2 = some (some s2))
    (hout : (phase P L X g).Out k1 k2 s2) : Compute.In P L X g k2 s2 := by
  obtain ⟨rfl, hE, hl, -⟩ := hout
  have hC := carried hpre hX hg hen hσ2 (by have := hen.le; omega) le_rfl
  have hb0 : ((X.tr g).take (k1 + len g)).countP (Execution.isBarId 0) = 5 :=
    congrArg Startup.Led.bars hl
  refine ⟨compute_entry hc hE, ?_⟩
  simp only [Compute.ledOf, Compute.ledEntry, hb0, hC.named, hC.matrix, hC.polls, hC.arrs,
    reduceCtorEq, ↓reduceIte, false_and]

/-- **The exit of the CarryLoad phase is the entry of the Producer phase**, for a thread of
the load warp: the state at `bar_5` with the entry registers, the entry ledger (five
`bar.sync 0`; the startup's initialization, arrival and 16 loads in thread 128; one successful
poll; nothing on the mbarriers of the load pipeline), and the successful poll of the state
mbarrier. -/
theorem producer_entered (hw : warp g = 4) {k2 : Nat} {s2 : D}
    (hσ2 : Frame.stateAt (code L) X g k2 = some (some s2))
    (hout : (phase P L X g).Out k1 k2 s2) : Producer.Entered P L X g k2 := by
  obtain ⟨rfl, hE, hl, -⟩ := hout
  have hC := carried hpre hX hg hen hσ2 (by have := hen.le; omega) le_rfl
  have ht := (warp_eq4_iff g).mp hw
  have ht0 : tid g ≠ 0 := by omega
  have h1 : ((X.tr g).take (k1 + len g)).countP (Execution.isBarId 0) = 5 :=
    congrArg Startup.Led.bars hl
  have h2 : ((X.tr g).take (k1 + len g)).countP Startup.isInit =
      if tid g = 128 then 1 else 0 := by
    have := congrArg Startup.Led.inits hl
    simpa [ledExit, Conversion.ledExit, Startup.ledExit, Startup.ledOf, ht0] using this
  have h3 : ((X.tr g).take (k1 + len g)).countP Startup.isArr =
      if tid g = 128 then 1 else 0 := congrArg Startup.Led.arrs hl
  have h4 : ((X.tr g).take (k1 + len g)).countP Startup.isIssue =
      if tid g = 128 then 16 else 0 := congrArg Startup.Led.issues hl
  have h5 : ((X.tr g).take (k1 + len g)).countP Startup.isOkPoll = 1 :=
    congrArg Startup.Led.polls hl
  refine ⟨⟨s2, hσ2, producer_entry hw hE⟩, ?_, hC.polled⟩
  simp only [Producer.ledOf, Producer.ledEntry, Producer.emptyLoc, Producer.fullLoc, h1, h2,
    h3, h4, h5, hC.polls, hC.arrs, hC.issues, reduceCtorEq, ↓reduceIte, false_and]

/-- **The exit of the CarryLoad phase is the entry of the Store phase**, for a thread of the
store warp: the state at `bar_5` with the kept registers, five `bar.sync 0`, one successful
poll of the state mbarrier and no other event of the classes of the Store phase's ledger. -/
theorem store_in (hw : warp g = 5) {k2 : Nat} {s2 : D}
    (hσ2 : Frame.stateAt (code L) X g k2 = some (some s2))
    (hout : (phase P L X g).Out k1 k2 s2) : Store.In P X g k2 s2 := by
  obtain ⟨rfl, hE, hl, -⟩ := hout
  have hC := carried hpre hX hg hen hσ2 (by have := hen.le; omega) le_rfl
  have hb0 : ((X.tr g).take (k1 + len g)).countP (Execution.isBarId 0) = 5 :=
    congrArg Startup.Led.bars hl
  have hcta : cta g = g / L.block := (block_div hpre).symm
  have hS : Store.stateBar P g = Bar.state.loc L (g / L.block) := by
    simp only [Store.stateBar, Bar.loc, Bar.off, hpre.sharedBase, hcta]
  have hF : ∀ o : Fin 2, Store.fullBar P g o.val = (Bar.storeFull o).loc L (g / L.block) := by
    intro o
    simp only [Store.fullBar, Bar.loc, Bar.off, hpre.sharedBase, hcta, Nat.add_assoc]
  have hEm : ∀ o : Fin 2, Store.emptyBar P g o.val = (Bar.storeEmpty o).loc L (g / L.block) := by
    intro o
    simp only [Store.emptyBar, Bar.loc, Bar.off, hpre.sharedBase, hcta, Nat.add_assoc]
  refine ⟨store_entry hw hE, ?_⟩
  have f0 := hF 0
  have f1 := hF 1
  have e0 := hEm 0
  have e1 := hEm 1
  simp only [Fin.val_zero, Fin.val_one] at f0 f1 e0 e1
  simp only [Store.ledOf, Store.ledEntry, hb0, hS, f0, f1, e0, e1, hC.polls, hC.arrs,
    hC.tstore, hC.commit, hC.bwait, hC.gwrite, reduceCtorEq, ↓reduceIte, false_and]

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end

section

public section

/-! # The exports of the CarryLoad phase, by contract

Facts about the events of a thread at the states of the phase, in the shapes the contracts of
the layers above ask for. A state "of the phase" is a followed state with the invariant
(`Inv P X g k1 k s`: before the 128 carry loads and the proxy fence) or with the exit condition
(`Out P X g k s`: before the `bar.sync 0` of instruction 1402). Hypotheses everywhere: the
precondition `Pre`, consistency, the thread is launched. The exports that need a count per
mbarrier or of a class that the phases before the tile loops do not count also take the
thread's history `Entered P L X g j0 k1` (`Links.lean`: the first exit of the startup phase at
`j0`, the entry of the CarryLoad phase at `k1`).

**Events in closed form** (`event_at` of `Trace.lean` is the general statement):

* `site_cases`, `pc_carry`, `kind_carry`, `compute_of_load`: where a state of the invariant
  is: at carry load `j` (a compute thread, `j` events after the entry) or at the proxy fence;
  instructions 765 to 1401, sub-step 0; a load site or the fence, so never a poll, a warp
  collective or a matrix site.
* `read_carry`: the event at carry load `j` is the read of the four bytes at `ldAddr P g j`.
* `fence_carry`: the event at the fence is `fence.proxy.async.shared::cta`.
* `bar_exit`: the event at the exit state is `bar.sync 0` (instruction 1402).
* `no_bar_carry`: no event at a state of the invariant is a barrier arrival.

**Protocol layer, `UnionFacts`** (`Proof/Protocol/UnionClass.lean`):

* `union_thread_carry`: field `thread` for the events of the phase: an access of a byte of the
  union region (the FP32 state buffer) is a read in the thread's own block, after the thread's
  successful poll of the state mbarrier, of class `early` (at most five `bar.sync 0` before).
* `bar_fence_exit`: field `bar_fence` for the sixth `bar.sync 0`: the event before the exit
  state is the proxy fence of the same thread.

**Protocol layer, `BarFacts`** (`Proof/Protocol/Init.lean`): `bar_ev_exit` (fields `shape` and
`bar0_pc` for the barrier at 1402: `bar.sync 0` at instruction 1402 with five earlier ones) and
`bar_sched_exit` (field `sched`: it is the sixth barrier arrival of any kind).

**Direct safety facts** (`Proof/Top/Wire.lean: DirectFacts`):

* `touch_carry`, `memTouches_carry`: what an operation issued at a state of the invariant
  touches: the four bytes of a carry load. `memTouches_exit`: the barrier touches nothing.
* `memSpaces_carry` (field `memSpaces`), `sharedFrame_carry` (field `sharedFrame`: the bytes
  lie in the FP32 state buffer, offsets 32768 to 98304 of the window of the thread's block).
* The control half of `computeNoUb` / `loadNoUb` / `storeNoUb`: `Trace.lean: carry_noUb` (no
  event of the phase is undefined behaviour, with no condition on the data), `carry_ok` (under
  the data condition `DataOk` the machine's successor is a state), `exit_event`, `exit_next`.

**Progress contract** (`Proof/Schedule/Defs.lean: RefProgress`), in the terms the fields
unfold to:

* `bar0_carry`, `bar0_exit`: field `bar0` (five `bar.sync 0` instructions lie below every
  instruction of the phase).
* `carried_inv`, `carried_exit`: the counts of `Links.lean: Carried` at a state of the phase,
  for the fields `bar8` (no named barrier), `matrix` (no matrix event), `arrState` (the load
  leader's arrival on and 16 loads completing on the state mbarrier), and the lower bounds
  `arrLoadEmpty` to `arrStoreEmpty` (the tile index is 0). `coll_carry`: field `coll`: the
  shuffles and elections are those of the startup's first exit.
* `barStep_exit`: field `barStep` for the barrier at 1402: sub-step 0, and the next state is at
  a later instruction (whatever the role: `after_bar_5_pc`).
* `leftOf`, `leftOf_dec`, `leftOf_entry`, `leftOf_exit`, `leftOf_le`: field `left_dec`: the
  number of events left in the phase as a function of the state (`1403 -` the instruction),
  which every step from a state of the invariant lowers by at least one; 638 or 2 at the
  entry (compute thread or not), 1 at the exit state. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32 PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar bar0Before bar0Pcs)

noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-! ### Where a state of the phase is -/

/-- The instruction of a position: `765 + 5 j` for carry load `j`, 1401 for the fence. -/
@[expose]
def pcOf : Pos → Nat
  | .ld j => 765 + 5 * j.val
  | .fence => 1401

theorem site_pcOf (pos : Pos) : pos.site.pc = pcOf pos := by
  cases pos with
  | ld j => exact ldSite_pc j.val j.isLt
  | fence => rfl

/-- A position has fewer events of the phase before it than the exit. -/
theorem done_lt_len {pos : Pos} {d : D} (h : RefAt P g pos d) : done g pos < len g := by
  cases pos with
  | ld j =>
    have hc : tid g < 128 := h.pos.1
    simp only [done, len, hc, ↓reduceIte]
    omega
  | fence =>
    simp only [done, len]
    split <;> omega

/-- **Where a state of the invariant is**: at carry load `j`, in a compute thread, `j` events
after the entry; or at the proxy fence, 128 events after the entry in a compute thread and at
the entry in a thread of the load or the store warp. -/
theorem site_cases {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) :
    (∃ j : Fin 128, s.site = ldSite j.val ∧ tid g < 128 ∧ k = k0 + j.val) ∨
      (s.site = .fenceProxy 1 ∧ k = k0 + if tid g < 128 then 128 else 0) := by
  obtain ⟨pos, hr, -, hd⟩ := hI
  cases pos with
  | ld j => exact .inl ⟨j, hr.site, hr.pos.1, hd⟩
  | fence => exact .inr ⟨hr.site, hd⟩

/-- **A state of the invariant is at an instruction from 765 to 1401, at sub-step 0.** -/
theorem pc_carry {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) :
    765 ≤ s.site.pc ∧ s.site.pc ≤ 1401 ∧ s.site.sub = 0 := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site, site_pcOf]
  cases pos with
  | ld j =>
    have := j.isLt
    exact ⟨by simp only [pcOf]; omega, by simp only [pcOf]; omega, ldSite_sub j.isLt⟩
  | fence => exact ⟨by decide, by decide, rfl⟩

/-- **A state of the invariant is at a load site or at the proxy fence** (so at no poll, no
shuffle or election, no matrix site and no barrier). -/
theorem kind_carry {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) :
    (∃ j, s.site = .load j) ∨ s.site = .fenceProxy 1 := by
  rcases site_cases hI with ⟨j, hs, -⟩ | ⟨hs, -⟩
  · refine .inl ⟨⟨31 + j.val, by omega⟩, ?_⟩
    rw [hs]
    simp only [ldSite, j.isLt, ↓reduceDIte]
  · exact .inr hs

/-- **Only a compute thread is at a carry load.** -/
theorem compute_of_load {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s)
    (hs : ∃ j, s.site = .load j) : tid g < 128 := by
  obtain ⟨j, hj⟩ := hs
  rcases site_cases hI with ⟨_, -, hc, -⟩ | ⟨hf, -⟩
  · exact hc
  · rw [hj] at hf
    cases hf

/-- The exit state is at instruction 1402, at sub-step 0. -/
theorem pc_exit {s : D} (ho : Exit P g s) : s.site.pc = 1402 ∧ s.site.sub = 0 := by
  rw [ho.site]
  exact ⟨rfl, rfl⟩

/-! ### The events in closed form -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The event at carry load `j`**: the read of the four bytes at `ldAddr P g j` (the swizzled
address of the thread's base pointer plus the constant of the load) of the shared window of
the thread's own block; the thread is a compute thread and the load is its event `k0 + j`. -/
theorem read_carry {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) {j : Nat}
    (hj : j < 128) (hs : s.site = ldSite j) :
    ∃ bs, bs.length = 4 ∧ e = ⟨765 + 5 * j,
      .rd { loc := ⟨.shared, cta g, ldAddr P g j⟩, size := 4 } bs⟩ ∧ tid g < 128 ∧
      k = k0 + j := by
  obtain ⟨pos, hr, hev, hd⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | ld j' =>
    obtain rfl : j'.val = j := ldSite_inj j'.isLt hj (hr.site.symm.trans hs)
    obtain ⟨bs, hbs, rfl⟩ := hev
    exact ⟨bs, hbs, rfl, hr.pos.1, hd⟩
  | fence => exact absurd (hs.symm.trans hr.site) (ldSite_ne_fence hj)

/-- **The event at the proxy fence** is `fence.proxy.async.shared::cta` (instruction 1401). -/
theorem fence_carry {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hs : s.site = .fenceProxy 1) :
    e = ⟨1401, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain ⟨pos, hr, hev, -⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | ld j => exact absurd (hr.site.symm.trans hs) (ldSite_ne_fence j.isLt)
  | fence => exact hev

omit hg in
/-- **The event at the exit state** is `bar.sync 0` (instruction 1402). -/
theorem bar_exit {k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ho : Exit P g s) :
    e = ⟨1402, .bar 0 none .sync⟩ :=
  exit_event hpre hX he hσ ho

/-- **No event at a state of the invariant is a barrier arrival.** -/
theorem no_bar_carry {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∀ pc id cnt m, e ≠ ⟨pc, .bar id cnt m⟩ := by
  obtain ⟨pos, -, hev, -⟩ := event_at hpre hX hg he hσ hI
  rintro pc id cnt m rfl
  rcases hev.kind_cases with ⟨_, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h

/-! ### The counts at a state of the phase -/

omit hpre hX hg in
/-- The ledger of a state of the invariant has five `bar.sync 0`. -/
theorem bars_inv {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) : bar0Before X (g, k) = 5 := by
  obtain ⟨pos, -, hl, -⟩ := hI
  exact congrArg Startup.Led.bars hl

omit hpre hX hg in
/-- The ledger of the exit state has five `bar.sync 0`. -/
theorem bars_exit {k : Nat} {s : D} (ho : Out P X g k s) : bar0Before X (g, k) = 5 :=
  congrArg Startup.Led.bars ho.2.1

/-- **The counts of `Carried` at a state of the invariant**: no named barrier, no matrix
event, no tensor store, commit, group wait or global write; one successful poll of the state
mbarrier and none of the others; the load leader's arrival and 16 loads on the state
mbarrier. -/
theorem carried_inv {j0 k1 k : Nat} {s : D} (hen : Entered P L X g j0 k1)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k1 k s) :
    Carried P L X g k := by
  obtain ⟨pos, hr, -, hd⟩ := id hI
  have := done_lt_len hr
  have := hen.le
  exact carried hpre hX hg hen hσ (by omega) (by omega)

/-- **The counts of `Carried` at the exit state.** -/
theorem carried_exit {j0 k1 k : Nat} {s : D} (hen : Entered P L X g j0 k1)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hout : (phase P L X g).Out k1 k s) :
    Carried P L X g k := by
  obtain ⟨rfl, -⟩ := hout
  have := hen.le
  exact carried hpre hX hg hen hσ (by omega) le_rfl

/-- **`RefProgress.coll` at a state of the invariant**: the thread's shuffles and elections
are those of its first exit from the startup phase. -/
theorem coll_carry {j0 k1 k : Nat} {s : D} (hen : Entered P L X g j0 k1)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k1 k s) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      ((X.tr g).take j0).countP V5.Progress.isWarpColl := by
  obtain ⟨pos, hr, -, hd⟩ := id hI
  have := done_lt_len hr
  have := hen.le
  exact coll_keep hpre hX hg hen hσ (by omega) (by omega)

/-! ### Protocol layer: the union region -/

/-- **`UnionFacts.thread` for the events of the phase**: an access, at a state of the
invariant, of a byte of the union region of block `c` is by a thread of block `c` that has
polled the state mbarrier of the block successfully, and it is an `early` access: a read with
at most five `bar.sync 0` before it. (The only accesses of the phase are the carry loads.) -/
theorem union_thread_carry {j0 k1 k c : Nat} {s : D} {a : Acc} {w : Bool} {l : Loc}
    {O : Protocol.Owners} (hen : Entered P L X g j0 k1)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k1 k s)
    (hacc : X.Access (g, k) a w) (hcov : a.Covers l) (hu : Protocol.InUnion L c l) :
    g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take k) ∧
      Protocol.ThreadClass L X O c g k w l := by
  have hC := carried_inv hpre hX hg hen hσ hI
  have hbar := bars_inv hI
  have key : ∀ e, X.get (g, k) = some e → ∀ a', AccessOf e a' → a'.loc.cta = cta g ∧
      ∀ bs pc, e ≠ ⟨pc, .wr a' bs⟩ := by
    intro e he a' ha'
    obtain ⟨pos, -, hev, -⟩ := event_at hpre hX hg he hσ hI
    cases pos with
    | ld j =>
      obtain ⟨bs, -, rfl⟩ := hev
      obtain rfl : a' = _ := ha'
      exact ⟨rfl, fun _ _ h => by cases h⟩
    | fence =>
      obtain rfl := hev
      exact ha'.elim
  have hc : g / L.block = c := by
    have h1 : a.loc.cta = cta g := by
      rcases hacc with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩ <;>
        exact (key _ he a rfl).1
    rw [block_div hpre, ← h1, ← hcov.2.1, hu.2.1]
  subst hc
  refine ⟨rfl, hC.polled, .early ?_ (by rw [hbar])⟩
  rcases hacc with ⟨bs, -, hw⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
  · exact hw
  · exact absurd rfl ((key _ he a rfl).2 bs pc)
  · obtain ⟨pos, -, hev, -⟩ := event_at hpre hX hg he hσ hI
    rcases hev.kind_cases with ⟨_, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h

omit hpre hX hg in
/-- **`UnionFacts.bar_fence` for the sixth `bar.sync 0`**: the event before the exit state is
the proxy fence of instruction 1401 of the same thread. -/
theorem bar_fence_exit {k : Nat} {s : D} (ho : Out P X g k s) :
    0 < k ∧ ∃ pcf, X.get (g, k - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ :=
  ⟨ho.2.2.1, 1401, ho.2.2.2⟩

/-! ### Protocol layer: the barrier at 1402 -/

omit hg in
/-- **`BarFacts.shape` and `bar0_pc` for the barrier of the exit state**: it is `bar.sync 0`
without a thread count, at instruction 1402, the sixth of the nine positions. -/
theorem bar_ev_exit {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ho : Out P X g k s) :
    mode = .sync ∧ id = 0 ∧ cnt = none ∧ pc = 1402 ∧ bar0Before X (g, k) = 5 ∧
      bar0Pcs[bar0Before X (g, k)]? = some pc := by
  have h := bar_exit hpre hX he hσ ho.1
  simp only [Event.mk.injEq, Kind.bar.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have hb := bars_exit ho
  refine ⟨rfl, rfl, rfl, rfl, hb, ?_⟩
  rw [hb]
  rfl

/-- **`BarFacts.sched` for the barrier of the exit state**: it is the sixth barrier arrival of
the thread (the five before it are `bar.sync 0`), which the schedule says is a `bar.sync 0`
whatever the role and the number of tiles `T`. -/
theorem bar_sched_exit {j0 k1 k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (hen : Entered P L X g j0 k1) (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hout : (phase P L X g).Out k1 k s)
    (compute : Bool) (T : Nat) :
    (id, cnt, mode) = Protocol.barSched compute T (((X.tr g).take k).countP Execution.isBar) := by
  have hC := carried_exit hpre hX hg hen hσ hout
  obtain ⟨rfl, rfl, rfl, -, hb, -⟩ := bar_ev_exit hpre hX he hσ hout.2
  have h5 : ((X.tr g).take k).countP Execution.isBar = 5 := hC.bars.trans hb
  rw [h5]
  simp [Protocol.barSched]

/-! ### Direct safety facts -/

/-- **What an event at a state of the invariant accesses**: the four bytes of a carry load,
in a compute thread. The phase issues no asynchronous operation. -/
theorem touch_carry {k0 k : Nat} {s : D} {a : Acc} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (ha : AccessOf e a ∨ AsyncOf e a) :
    ∃ j : Fin 128, a = { loc := ⟨.shared, cta g, ldAddr P g j.val⟩, size := 4 } ∧
      tid g < 128 := by
  obtain ⟨pos, hr, hev, -⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := hev
    rcases ha with ha | ha
    · exact ⟨j, ha, hr.pos.1⟩
    · exact ha.elim
  | fence =>
    obtain rfl := hev
    rcases ha with ha | ha <;> exact ha.elim

/-- **What a memory operation issued at a state of the invariant touches**
(`Execution.MemTouches`: thread accesses, `nc` reads, the stages of asynchronous operations):
the four bytes of a carry load. -/
theorem memTouches_carry {k0 k : Nat} {s : D} {r : AsyncCopy.Ref} {a : Acc}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∃ j : Fin 128, a = { loc := ⟨.shared, cta g, ldAddr P g j.val⟩, size := 4 } ∧
      tid g < 128 := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_carry hpre hX hg he hσ hI ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_carry hpre hX hg hnc hσ hI (.inl rfl)

omit hg in
/-- The barrier of the exit state touches no memory. -/
theorem memTouches_exit {k : Nat} {s : D} {r : AsyncCopy.Ref} {a : Acc}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ho : Exit P g s) : False := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    obtain rfl := bar_exit hpre hX he hσ ho
    rcases ha with ha | ha <;> exact ha.elim
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    have := bar_exit hpre hX hnc hσ ho
    cases this

/-- **`DirectFacts.memSpaces` for the phase**: what it touches is shared memory. -/
theorem memSpaces_carry {k0 k : Nat} {s : D} {r : AsyncCopy.Ref} {a : Acc}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    a.loc.space = .shared ∨ a.loc.space = .global := by
  obtain ⟨j, rfl, -⟩ := memTouches_carry hpre hX hg hr ht hσ hI
  exact .inl rfl

/-- **`DirectFacts.sharedFrame` for the phase**: the bytes a carry load reads are bytes of the
FP32 state buffer (offsets 32768 to 98304) of the window of the thread's own block. -/
theorem sharedFrame_carry {k0 k : Nat} {s : D} {r : AsyncCopy.Ref} {a : Acc}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    a.loc.cta = g / L.block ∧ P.sharedBase + 32768 ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  obtain ⟨j, rfl, hc⟩ := memTouches_carry hpre hX hg hr ht hσ hI
  obtain ⟨f1, f2, -⟩ := ldAddr_frame hpre hc j.isLt
  exact ⟨(block_div hpre).symm, f1, f2⟩

end

/-! ### Progress: `bar0`, `barStep`, the events left -/

/-- Five `bar.sync 0` instructions lie below an instruction from 622 to 1402. -/
theorem bar0_five {pc : Nat} (h1 : 621 < pc) (h2 : pc ≤ 1402) :
    (bar0Pcs.filter (· < pc)).length = 5 := by
  have e1 : decide (85 < pc) = true := decide_eq_true (by omega)
  have e2 : decide (110 < pc) = true := decide_eq_true (by omega)
  have e3 : decide (379 < pc) = true := decide_eq_true (by omega)
  have e4 : decide (620 < pc) = true := decide_eq_true (by omega)
  have e5 : decide (621 < pc) = true := decide_eq_true (by omega)
  have e6 : decide (1402 < pc) = false := decide_eq_false (by omega)
  have e7 : decide (3113 < pc) = false := decide_eq_false (by omega)
  have e8 : decide (3775 < pc) = false := decide_eq_false (by omega)
  have e9 : decide (3834 < pc) = false := decide_eq_false (by omega)
  simp [bar0Pcs, List.filter, e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- **`RefProgress.bar0` for a state of the invariant**: the thread's `bar.sync 0` count is
the number of `bar.sync 0` instructions below the state's instruction. -/
theorem bar0_carry {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨h1, h2, -⟩ := pc_carry hI
  rw [bar0_five (by omega) (by omega)]
  exact bars_inv hI

/-- **`RefProgress.bar0` at the exit state.** -/
theorem bar0_exit {k : Nat} {s : D} (ho : Out P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  rw [(pc_exit ho.1).1, bar0_five (by omega) le_rfl]
  exact bars_exit ho

variable {L : Launch} {g : Nat}

private theorem tail_1436_pc (d : D) : 1402 < (tail_1436 L g d).site.pc := by
  unfold tail_1436
  dsimp only
  decide

private theorem tail_1412_pc (d : D) : 1402 < (tail_1412 L g d).site.pc := by
  unfold tail_1412
  dsimp only
  split
  · dsimp only
    decide
  · exact tail_1436_pc _

private theorem tail_2117_pc (d : D) : 1402 < (tail_2117 L g d).site.pc := by
  unfold tail_2117
  dsimp only
  split <;> (dsimp only; decide)

private theorem tail_2949_pc (d : D) : 1402 < (tail_2949 L g d).site.pc := by
  unfold tail_2949
  dsimp only
  repeat' split
  all_goals (dsimp only; decide +kernel)

private theorem after_bar_5_pc (d : D) : 1402 < (after_bar_5 L g d).site.pc := by
  unfold after_bar_5
  dsimp only
  split
  · split
    · split
      · dsimp only
        decide
      · exact tail_2949_pc _
    · split
      · dsimp only
        decide
      · split
        · dsimp only
          decide
        · exact tail_2117_pc _
  · split
    · split
      · dsimp only
        decide
      · dsimp only
        decide
    · exact tail_1412_pc _

/-- **`RefProgress.barStep` for the barrier at 1402**: the barrier event is fired at sub-step
0 and the next state is at a later instruction. -/
theorem barStep_exit {k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ho : Exit P g s)
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    s.site.sub = 0 ∧ s.site.pc < s'.site.pc := by
  rw [Frame.stateAt_succ he, hσ] at hσ'
  have hn : Thread.next L g s e = some (some s') := hσ'
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = .bar 5 := ho.site
  rw [next_bar_5] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  obtain ⟨h1, h2⟩ := pc_exit ho
  exact ⟨h2, by rw [h1]; exact after_bar_5_pc _⟩

/-- **The events left in the phase, as a function of the state**: the distance of the state's
instruction from the instruction after the barrier at 1402. It is at most 638 at a carry load,
2 at the fence and 1 at the exit state; the measure of a whole run is this number plus the
measure the tile loop gives the state after the barrier. -/
@[expose]
def leftOf (d : D) : Nat := 1403 - d.site.pc

theorem leftOf_le (d : D) : leftOf d ≤ 1403 := Nat.sub_le _ _

theorem leftOf_exit {s : D} (ho : Exit P g s) : leftOf s = 1 := by
  simp only [leftOf, (pc_exit ho).1]

/-- **The events left at the entry of the phase**: 638 for a compute thread (at its first
carry load, instruction 765), 2 for a thread of the load or the store warp (at the fence). -/
theorem leftOf_entry {s : D} (h : Entry P g s) :
    leftOf s = if tid g < 128 then 638 else 2 := by
  have hs := h.site
  by_cases hc : tid g < 128 <;> simp only [hc, ↓reduceIte] at hs ⊢ <;> rw [leftOf, hs] <;> rfl

/-- The instructions of two positions, the second with one more event before it. -/
theorem pcOf_lt {pos pos' : Pos} {d d' : D} (h : RefAt P g pos d) (h' : RefAt P g pos' d')
    (hd : done g pos' = done g pos + 1) : pcOf pos < pcOf pos' ∧ pcOf pos' ≤ 1401 := by
  cases pos with
  | ld j =>
    cases pos' with
    | ld j' =>
      have := j'.isLt
      simp only [done] at hd
      simp only [pcOf]
      omega
    | fence =>
      have := j.isLt
      simp only [pcOf]
      omega
  | fence =>
    cases pos' with
    | ld j' =>
      have hc : tid g < 128 := h'.pos.1
      have := j'.isLt
      simp only [done, hc, ↓reduceIte] at hd
      omega
    | fence =>
      simp only [done] at hd
      omega

/-- **`RefProgress.left_dec` for a step from a state of the invariant**: the successor has at
least one event less left (it is at a later instruction, at most 1402). -/
theorem leftOf_dec (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k0 k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hn : Thread.next L g s e = some (some s')) : leftOf s' + 1 ≤ leftOf s := by
  obtain ⟨pos, hr, -, hd⟩ := id hI
  have hpc : s.site.pc = pcOf pos := by rw [hr.site, site_pcOf]
  rcases inv_next hpre hX hg he hσ hI hn with ⟨pos', hr', -, hd'⟩ | ⟨hk, hE, -⟩
  · have hpc' : s'.site.pc = pcOf pos' := by rw [hr'.site, site_pcOf]
    obtain ⟨h1, h2⟩ := pcOf_lt hr hr' (by omega)
    simp only [leftOf, hpc, hpc']
    omega
  · obtain ⟨-, h2, -⟩ := pc_carry hI
    simp only [leftOf, (pc_exit hE).1]
    omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad

end
end
