-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Assembly_DirectData
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Sites
import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
public import Kernels.FlashKdaFwd.Proof.Ref.Conversion_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.CarryLoad_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Reach
import Kernels.FlashKdaFwd.Proof.Ref.Producer_Loads
public import Kernels.FlashKdaFwd.Proof.Ref.Source_Address
public import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
import Lemmas.V5.Core.Exec
import Lemmas.Hw.Step.ExitLast
public import Kernels.FlashKdaFwd.Assumptions
public import Kernels.FlashKdaFwd.Proof.Values.TileClaim
import Kernels.FlashKdaFwd.Proof.Values.TileAlgebra
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Conversion
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Lemmas.Hw.Step.TensorDrain
import Kernels.FlashKdaFwd.Proof.Ref.Store_Direct
import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf asyncFootprint_asyncOf)
open PTX.V5 (okPoll arrivesOn arrivals)

/-! # Object and memory facts for correctness -/

section

public section

/-!
# What an event of the kernel does to memory

Seven fields of `DirectFacts` (`Proof/Top/Wire.lean`) and the premise `TensorSources` are about
the memory operations of an execution: the accesses of thread events and the stages of the
asynchronous operations (tensor loads and tensor stores) that thread events issue. This file
classifies every event of a thread that is not undefined behaviour, once, by a case split over
the seven phases of the thread's run (`Assembly.Stage`); `Direct.lean` reads the fields off the
classification.

**Words.** The *window* of a thread is the first 98304 bytes of the shared memory of its own
thread block (`InWin`): the data part, in front of the eleven mbarrier objects. A *launch input
byte* is a byte of global memory that the launch allocates and that is no byte of the output
array and no byte of the final state (`Input`). A *footprint* is an address range `Acc` with
its size. A tensor copy (a load or a store) is issued by one thread event and consists of
*stages*, one read and one write per byte of its box (`AsyncCopy.Part`); a *reference*
(`AsyncCopy.Ref`) names a thread event or one stage of the operation it issued.

**`MemEv P L mem0 X g k e`**: the event `e` of thread `g` at trace position `k` is

* `quiet`: no access and no tensor copy (barriers, polls, arrivals, fences, matrix events,
  elections, shuffles, group commits and waits, the `ret`);
* `rdWin`, `wrWin`: a read, a write of a footprint in the thread's window;
* `rdIn`: a read of launch input bytes (the 21 loads of the offsets array);
* `wrElem`: a write of global memory at a state of the Store phase (an element store of a
  partial last tile);
* `load`: a tensor load, of the initial state or of a tile, whose every source byte is a
  launch input byte and whose every destination byte is in the window;
* `tile`: a tensor store at a state of the Store phase (a full tile);
* `final`: a tensor store of a thread in the epilogue (the final state).

`memEv` proves it for every event that is not undefined behaviour, from the closed-form events
of the phases: `Startup.event_at`, `Conversion.event_at`, `CarryLoad.event_at`,
`Compute.Proto.ev_at`, `Producer.producer_good`, `Store.store_good`, `Epilogue.event_at`.

**The generic part** (no phase): `footprint_cases` says which event issued a stage with a
footprint and which stage it is; `intent_thread` is the same for a thread access.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Footprints and stages, for any execution -/

/-- **Which event issued an asynchronous stage with a footprint**: a tensor load (the stage is
the read or the write of one byte of its box), a tensor store (the read, the write, or the
old-value read of a reduction), or an event that is neither. -/
theorem footprint_cases {i : EvId} {p : AsyncCopy.Part} {a : Acc}
    (h : X.AsyncFootprint i p a) :
    (∃ pc al sp x y z, X.get i = some ⟨pc, .tensorIssue al sp⟩ ∧ a.size = 1 ∧
      ((p = .read (.load x y z) ∧ TensorCopy.readLoc sp x y z = some a.loc) ∨
        (p = .write (.load x y z) ∧ TensorCopy.writeLoc sp x y z = some a.loc))) ∨
    (∃ pc al sp x y z, X.get i = some ⟨pc, .tensorStore al sp⟩ ∧ a.size = 1 ∧
      ((p = .read (.store x y z) ∧ TensorStore.readLoc sp x y z = some a.loc) ∨
        (p = .write (.store x y z) ∧ TensorStore.writeLoc sp x y z = some a.loc) ∨
        (p = .old (.store x y z) ∧ sp.reduce.isSome))) ∨
    ∃ e, X.get i = some e ∧ (∀ al sp, e.kind ≠ .tensorIssue al sp) ∧
      ∀ al sp, e.kind ≠ .tensorStore al sp := by
  rcases p with sl | sl | sl | t | _ | _ | _ | r | ⟨isB, index⟩ | _ | _
  · rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · rcases h with ⟨s, ⟨pc, he⟩, hsrc⟩ | ⟨pc, he⟩
      · exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
      · exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact .inl ⟨pc, addr, s, x, y, k, he, hs, .inl ⟨rfl, hl⟩⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact .inr (.inl ⟨pc, addr, s, x, y, k, he, hs, .inl ⟨rfl, hl⟩⟩)
    · exact h.elim
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
    · exact h.elim
  · rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · obtain ⟨s, ⟨pc, he⟩, -, hd⟩ := h
      exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact .inl ⟨pc, addr, s, x, y, k, he, hs, .inr ⟨rfl, hl⟩⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact .inr (.inl ⟨pc, addr, s, x, y, k, he, hs, .inr (.inl ⟨rfl, hl⟩)⟩)
    · obtain ⟨s, targets, ⟨pc, he⟩, hc, rfl⟩ := h
      exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
    · exact h.elim
    · obtain ⟨s, ⟨pc, he⟩, hj⟩ := h
      exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
  · rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · exact h.elim
    · exact h.elim
    · obtain ⟨s, addr, ⟨pc, he⟩, hred, hl, hs⟩ := h
      exact .inr (.inl ⟨pc, addr, s, x, y, k, he, hs, .inr (.inr ⟨rfl, hred⟩)⟩)
    · exact h.elim
    · exact h.elim
    · obtain ⟨s, r, ⟨pc, he⟩, -, hj⟩ := h
      exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · obtain ⟨hs, ⟨d, s, ac, mask, ⟨pc, he⟩, hl⟩ | ⟨c, k, cta, ⟨pc, he⟩, -, hk, -, hl⟩⟩ := h
    · exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
    · exact .inr (.inr ⟨_, he, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)
  · exact h.elim
  · exact h.elim

/-- **A thread access is the footprint of its event**: a read, a write, or an atomic
read-modify-write. -/
theorem intent_thread {i : EvId} {a : Acc} {w : Bool} (h : X.Intent (.thread i) a w) :
    (∃ pc bs, X.get i = some ⟨pc, .rd a bs⟩ ∧ w = false) ∨
      (∃ pc bs, X.get i = some ⟨pc, .wr a bs⟩ ∧ w = true) ∨
      ∃ pc old new, X.get i = some ⟨pc, .rmw a old new⟩ := by
  rcases h with ⟨bs, ⟨pc, he⟩, hw⟩ | ⟨bs, ⟨pc, he⟩, hw⟩ | ⟨old, new, pc, he⟩
  · exact .inl ⟨pc, bs, he, hw⟩
  · exact .inr (.inl ⟨pc, bs, he, hw⟩)
  · exact .inr (.inr ⟨pc, old, new, he⟩)

/-! ### The classes -/

/-- **The window of thread `g`**: `n` bytes at `l` lie in the data part (the first 98304
bytes) of the shared memory of the thread's own block. -/
@[expose]
def InWin (P : Params) (L : Launch) (g : Nat) (l : Loc) (n : Nat) : Prop :=
  l.space = .shared ∧ l.cta = g / L.block ∧ P.sharedBase ≤ l.addr ∧
    l.addr + n ≤ P.sharedBase + 98304

/-- **A launch input byte**: allocated at launch, no byte of the output array and no byte of
the final state. -/
@[expose]
def Input (P : Params) (mem0 : Mem0) (l : Loc) : Prop :=
  mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l

/-- **An event that touches no memory and issues no tensor copy.** -/
@[expose]
def Quiet (e : Event) : Prop :=
  (∀ a, ¬ AccessOf e a) ∧ (∀ a, ¬ AsyncOf e a) ∧ (∀ al sp, e.kind ≠ .tensorIssue al sp) ∧
    ∀ al sp, e.kind ≠ .tensorStore al sp

/-- Close `Quiet e` for an event `e` written out with a kind that has no footprint. -/
macro "direct_quiet" : tactic =>
  `(tactic| exact ⟨fun _ h => h, fun _ h => h, fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩)

/-- **What the event `e` of thread `g` at trace position `k` does to memory**: see the file
header. -/
inductive MemEv (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) (g k : Nat) :
    Event → Prop where
  /-- No access, no tensor copy. -/
  | quiet {e : Event} (h : Quiet e) : MemEv P L mem0 X g k e
  /-- A read in the window. -/
  | rdWin {pc : Nat} {a : Acc} {bs : List (Option Byte)} (h : InWin P L g a.loc a.size) :
      MemEv P L mem0 X g k ⟨pc, .rd a bs⟩
  /-- A read of launch input bytes. -/
  | rdIn {pc : Nat} {a : Acc} {bs : List (Option Byte)} (hs : a.loc.space = .global)
      (h : ∀ l, a.Covers l → Input P mem0 l) : MemEv P L mem0 X g k ⟨pc, .rd a bs⟩
  /-- A write in the window. -/
  | wrWin {pc : Nat} {a : Acc} {bs : List Byte} (h : InWin P L g a.loc a.size) :
      MemEv P L mem0 X g k ⟨pc, .wr a bs⟩
  /-- A write of global memory, at a state of the Store phase. -/
  | wrElem {pc : Nat} {a : Acc} {bs : List Byte} {s : D} (hσ : At (code L) X g k s)
      (hI : Store.Inv P X g k s) (hs : a.loc.space = .global) :
      MemEv P L mem0 X g k ⟨pc, .wr a bs⟩
  /-- A tensor load: of the initial state or of a tile; its source bytes are launch input
  bytes, its destination bytes are in the window. -/
  | load {pc al : Nat} {sp : TensorCopy.Spec}
      (hsh : (∃ j < 16, sp = Startup.stateSpec P L g j) ∨
        ∃ tt < Producer.tilesOf P g, ∃ p < 70, sp = Producer.tileLoad P L g tt p)
      (hrd : ∀ x y z l, TensorCopy.readLoc sp x y z = some l → Input P mem0 l)
      (hwr : ∀ x y z l, TensorCopy.writeLoc sp x y z = some l → InWin P L g l 1) :
      MemEv P L mem0 X g k ⟨pc, .tensorIssue al sp⟩
  /-- A tensor store at a state of the Store phase. -/
  | tile {pc al : Nat} {sp : TensorStore.Spec} {s : D} (hσ : At (code L) X g k s)
      (hI : Store.Inv P X g k s) : MemEv P L mem0 X g k ⟨pc, .tensorStore al sp⟩
  /-- A tensor store of a thread in the epilogue, which it entered at position `j0`. -/
  | final {pc al : Nat} {sp : TensorStore.Spec} {j0 : Nat} (hE : Epilogue.Entered P L X g j0)
      (hj : j0 ≤ k) : MemEv P L mem0 X g k ⟨pc, .tensorStore al sp⟩

/-! ### The classification, by stage -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- The startup phase. -/
theorem startup_mem {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Startup.InvE P X g k s) : MemEv P L mem0 X g k e := by
  rcases Startup.event_at hpre hX hg he hσ with ⟨pos, hr, -, hev⟩ | h
  · rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Startup.Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      exact .quiet (by direct_quiet)
    · obtain ⟨v, ok, rfl⟩ := hev
      exact .quiet (by direct_quiet)
    · subst hev
      exact .quiet (by direct_quiet)
    · subst hev
      exact .quiet (by direct_quiet)
    · subst hev
      exact .quiet (by direct_quiet)
    · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
      exact .rdIn rfl fun l hc => Startup.offsets_frame hpre hi hc
    · subst hev
      exact .quiet (by direct_quiet)
    · subst hev
      refine .load (.inl ⟨j.val, j.isLt, rfl⟩) (fun x y z l h => ?_) fun x y z l h => ?_
      · obtain ⟨k', hk', rfl⟩ := (Source.stateSource hpre g hg j.val j.isLt).2 x y z l h
        exact Startup.initial_frame hpre hk'
      · obtain ⟨hsp, hc, hlo, hhi⟩ := writeLoc_range h
        have h8 : mapBytes 8 = 4096 := rfl
        have := j.isLt
        exact ⟨hsp, hc, by omega, by omega⟩
    · obtain ⟨ok, rfl⟩ := hev
      exact .quiet (by direct_quiet)
  · exact absurd h hI.inv.not_left

/-- The Conversion phase. -/
theorem conversion_mem {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Conversion.Inv P X g j0 k s)
    (hne : ∀ f, e.kind ≠ .ub f) : MemEv P L mem0 X g k e := by
  obtain ⟨pos, hr, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
  have hwin : ∀ a, AccessOf e a → InWin P L g a.loc a.size := fun a ha => by
    rcases Conversion.touch_conversion hpre hX hg he hσ hI (.inl ha) with
      ⟨el, hel, rfl⟩ | ⟨el, hel, -, rfl⟩
    · obtain ⟨h1, h2, -, -⟩ := Conversion.rdAddr_frame hpre hel
      exact ⟨rfl, (block_div hpre).symm, by simp only; omega, by simp only; omega⟩
    · obtain ⟨h1, h2, -, -⟩ := Conversion.wrAddr_frame hpre hel
      exact ⟨rfl, (block_div hpre).symm, by simp only; omega, by simp only; omega⟩
  cases pos with
  | fence =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)
  | ld j u =>
    obtain ⟨bs, -, rfl⟩ := hev
    exact .rdWin (hwin _ rfl)
  | st j u =>
    rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
    · exact .wrWin (hwin _ rfl)
    · exact absurd rfl (hne f)
  | bar j =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)

/-- The CarryLoad phase. -/
theorem carryLoad_mem {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : CarryLoad.Inv P X g j0 k s) : MemEv P L mem0 X g k e := by
  obtain ⟨pos, hr, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
  cases pos with
  | ld j =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨f1, f2, -⟩ := CarryLoad.ldAddr_frame hpre hr.pos.1 j.isLt
    exact .rdWin ⟨rfl, (block_div hpre).symm, by simp only; omega, by simp only; omega⟩
  | fence =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)

omit hpre hX hg in
/-- The class of the address of each accessing position of a tile: a row of 16 bytes at a
register of the bfloat16 state copy, of the input stage or of the output stage; a gate logit
(2 bytes at `%r1642` plus 36864 or 36880); a decay factor (4 bytes at `%r1708` plus a multiple
of 4 from 49280 to 49760). -/
theorem addr_class : ∀ n : Fin 268, (Compute.Proto.addrOf n).2.2 ≠ 0 →
    ((Compute.Proto.addrOf n).2.1 = 0 ∧ (Compute.Proto.addrOf n).2.2 = 16 ∧
      ((Compute.Proto.addrOf n).1 ∈ Compute.accRegs ∨
        (Compute.Proto.addrOf n).1 ∈ Compute.inRegs ∨
        (Compute.Proto.addrOf n).1 ∈ Compute.outRegs)) ∨
    ((Compute.Proto.addrOf n).1 = 1948 ∧
      ((Compute.Proto.addrOf n).2.1 = 36864 ∨ (Compute.Proto.addrOf n).2.1 = 36880) ∧
      (Compute.Proto.addrOf n).2.2 = 2) ∨
    ((Compute.Proto.addrOf n).1 = 2014 ∧ 49280 ≤ (Compute.Proto.addrOf n).2.1 ∧
      (Compute.Proto.addrOf n).2.1 ≤ 49760 ∧ (Compute.Proto.addrOf n).2.1 % 4 = 0 ∧
      (Compute.Proto.addrOf n).2.2 = 4) := by
  decide +kernel

omit hX hg in
/-- **The footprint of an accessing position of a tile lies in the first 95104 bytes of the
window**: the bfloat16 state copy, the three input stages and the two output stages. -/
theorem acc_frame (hc : tid g < 128) {t n : Nat} (hn : n < 268)
    (ha : (Compute.Proto.addrOf n).2.2 ≠ 0) :
    P.sharedBase ≤ Compute.regVal P g t (Compute.Proto.addrOf n).1 +
        (Compute.Proto.addrOf n).2.1 ∧
      Compute.regVal P g t (Compute.Proto.addrOf n).1 + (Compute.Proto.addrOf n).2.1 +
        (Compute.Proto.addrOf n).2.2 ≤ P.sharedBase + 95104 := by
  have b3 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hclass := addr_class ⟨n, hn⟩ ha
  simp only [Fin.val_mk] at hclass
  rcases hclass with ⟨h0, h16, hr | hr | hr⟩ | ⟨h1, hcc, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have := Compute.acc_addr hpre hc (t := t) hr
    omega
  · have := Compute.in_addr hpre hc (t := t) hr
    omega
  · have := Compute.out_addr hpre hc (t := t) hr
    omega
  · have := Compute.gate_addr hpre hc (t := t) hcc
    rw [h1, h2]
    omega
  · have := Compute.decay_addr hpre hc (t := t) h2 h3 h4
    rw [h1, h5]
    omega

omit hg in
/-- The Compute phase. -/
theorem compute_mem {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Compute.Inv P L X g j0 k s)
    (hne : ∀ f, e.kind ≠ .ub f) : MemEv P L mem0 X g k e := by
  obtain ⟨pos, hR, -⟩ := hI
  have hev := Compute.Proto.ev_at hpre hX hR hσ he
  cases pos with
  | entry =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    rcases Compute.Proto.pos_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h264⟩
    · obtain ⟨ok, rfl⟩ := Compute.Proto.evAt_0.mp hev
      exact .quiet (by direct_quiet)
    · obtain ⟨ok, rfl⟩ := Compute.Proto.evAt_1.mp hev
      exact .quiet (by direct_quiet)
    · rw [Compute.Proto.evAt_264.mp hev]
      exact .quiet (by direct_quiet)
    · rw [Compute.Proto.evAt_265.mp hev]
      exact .quiet (by direct_quiet)
    · rw [Compute.Proto.evAt_266.mp hev]
      exact .quiet (by direct_quiet)
    · rw [Compute.Proto.evAt_267.mp hev]
      exact .quiet (by direct_quiet)
    · rw [Compute.Proto.evAt_body h2 h264] at hev
      obtain ⟨pc, kd⟩ := e
      by_cases ha : (Compute.Proto.addrOf n).2.2 = 0
      · rw [ite_eq_left ha] at hev
        rcases hev with ⟨op, own, recv, h⟩ | ⟨f, h⟩
        · simp only at h
          subst h
          exact .quiet (by direct_quiet)
        · exact absurd h (hne f)
      · rw [ite_eq_right ha] at hev
        have hfr := acc_frame hpre (Compute.Proto.refAt_compute hR) (t := t) hn ha
        have hwin : InWin P L g (Compute.Proto.accOf P L g t n).loc
            (Compute.Proto.accOf P L g t n).size :=
          ⟨rfl, rfl, hfr.1, by simp only [Compute.Proto.accOf]; omega⟩
        rcases hev with ⟨bs, h, -⟩ | ⟨bs, h, -⟩
        · simp only at h
          subst h
          exact .rdWin hwin
        · simp only at h
          subst h
          exact .wrWin hwin

/-- The Producer phase. -/
theorem producer_mem (hw : warp g = 4) {k : Nat} {s : D} {e : Event}
    (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Producer.Inv P L X g k s) : MemEv P L mem0 X g k e := by
  obtain ⟨pos, w, p, x, rfl, hr, hl, hev, -⟩ := Producer.producer_good hpre hX hg hw he hσ hI
  obtain ⟨pc, kd⟩ := e
  cases pos with
  | entry =>
    cases hev
    exact .quiet (by direct_quiet)
  | poll c u =>
    obtain ⟨ok, h⟩ := hev
    cases h
    exact .quiet (by direct_quiet)
  | arrive c u =>
    cases hev
    exact .quiet (by direct_quiet)
  | tail j =>
    obtain ⟨ok, h⟩ := hev
    cases h
    exact .quiet (by direct_quiet)
  | load c u i =>
    have hk := hev
    simp only [Producer.Ev, Event.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨tt, j, htt, hj, -, -, hsp, -⟩ := Producer.issue_shape hr hl hev
    rw [hsp]
    refine .load (.inr ⟨tt, htt, j, hj, rfl⟩) (fun x y z l h => ?_) fun x y z l h => ?_
    · exact Source.tileSource hpre g hg tt htt j hj x y z l h
    · obtain ⟨⟨hsp', hc, -, -⟩, hlo, hhi, -⟩ := Producer.tileLoad_writeLoc hpre hj h
      have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
      have hd := Producer.dstAbs_form j hj
      have hb : Protocol.loadBytes j ≤ 512 := by
        unfold Protocol.loadBytes
        split_ifs <;> decide
      refine ⟨hsp', hc, ?_, ?_⟩
      · split_ifs at hd <;> omega
      · simp only [Protocol.loadBytes] at hhi
        split_ifs at hd hhi <;> omega

/-- The Store phase. -/
theorem store_mem {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Store.Inv P X g k s) (hne : ∀ f, e.kind ≠ .ub f) :
    MemEv P L mem0 X g k e := by
  obtain ⟨pos, hr, -, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
  have hrd : ∀ {t row c m : Nat}, Store.Row P g t row c s → m < 4 →
      InWin P L g (Store.rdAcc P g t row c m).loc (Store.rdAcc P g t row c m).size := by
    intro t row c m hrow hm
    obtain ⟨hpart, hr16, hc, -⟩ := hrow
    have h2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
    exact ⟨rfl, (block_div hpre).symm, by simp only [Store.rdAcc]; omega,
      by simp only [Store.rdAcc]; omega⟩
  cases pos with
  | entry =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)
  | wait t =>
    obtain ⟨ok, rfl⟩ := hev
    exact .quiet (by direct_quiet)
  | ts t i =>
    rw [show e = _ from hev]
    exact .tile hσ hI
  | commit t =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)
  | ld0 t row c =>
    obtain ⟨bs, -, rfl⟩ := hev
    exact .rdWin (hrd hr.pos.2 (by decide))
  | ld1 t row c v0 =>
    obtain ⟨bs, -, rfl⟩ := hev
    exact .rdWin (hrd hr.pos.2 (by decide))
  | ld2 t row c v0 v1 =>
    obtain ⟨bs, -, rfl⟩ := hev
    exact .rdWin (hrd hr.pos.2 (by decide))
  | ld3 t row c v0 v1 v2 =>
    obtain ⟨bs, -, rfl⟩ := hev
    exact .rdWin (hrd hr.pos.2 (by decide))
  | gst t row c j =>
    rcases hev with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · exact .wrElem hσ hI rfl
    · exact absurd rfl (hne f)
  | bwait t =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)
  | arrive t =>
    rw [show e = _ from hev]
    exact .quiet (by direct_quiet)

/-- The epilogue. -/
theorem epilogue_mem {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hE : Epilogue.Entered P L X g j0) (hj : j0 ≤ k)
    (hI : Epilogue.Inv P L X g j0 k s) (hne : ∀ f, e.kind ≠ .ub f) :
    MemEv P L mem0 X g k e := by
  obtain ⟨pos, hr, hon, -, -, -, hex⟩ := Epilogue.event_at hpre hX hg he hσ hI
  cases pos with
  | st j =>
    rcases hex with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · have hbd := Epilogue.stAddr_bounds hpre hon j
      exact .wrWin ⟨rfl, rfl, by simp only [Epilogue.stAcc]; omega,
        by simp only [Epilogue.stAcc]; omega⟩
    · exact absurd rfl (hne f)
  | ts i =>
    rw [show e = _ from hex]
    exact .final hE hj
  | bar7 =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | fence =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | bar8 =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | commit =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | bwait =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | bar9 =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)
  | exit =>
    rw [show e = _ from hex]
    exact .quiet (by direct_quiet)

omit hg in
/-- **Every event of a thread that is not undefined behaviour is classified.** -/
theorem memEv {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hne : ∀ f, e.kind ≠ .ub f) :
    MemEv P L mem0 X g k e := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he hne
  cases hst with
  | startup hI => exact startup_mem hpre hX hg he hσ hI
  | conversion _ _ hI => exact conversion_mem hpre hX hg he hσ hI hne
  | carryLoad _ _ hI => exact carryLoad_mem hpre hX hg he hσ hI
  | compute _ _ _ _ hI => exact compute_mem hpre hX he hσ hI hne
  | producer hr _ _ _ hI => exact producer_mem hpre hX hg hr he hσ hI
  | store _ _ _ _ hI _ => exact store_mem hpre hX hg he hσ (hI hub) hne
  | epilogue past hj _ hI =>
    exact epilogue_mem hpre hX hg he hσ ⟨_, past.state, past.into⟩ hj (hI hub) hne

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct

end
end

section

public section

/-!
# Assembly, group A: the sixteen fields of `BarFacts`, `InitFacts` and `LifeFacts`

The protocol layer (`Proof/Protocol/`) proves its theorems about the kernel's barriers and
memory barriers from contracts about the events of single threads. This file proves three of
those contracts for every consistent execution under the precondition: `Protocol.BarFacts`
(`Bars.lean`, 8 fields), `Protocol.InitFacts` (`Init.lean`, 4 fields) and `Protocol.LifeFacts`
(`Life.lean`, 4 fields). `FactsA.lean` states the three final theorems.

**Words.** An *event* of thread `g` is `X.get (g, k)`, its `k`-th event. A *followed state* at
`k` is the state `s` of the thread's machine before that event (`At (code L) X g k s`);
`s.site.pc` is the index of the instruction the state is at. A *stage* is one of the seven
phases of a thread's run (startup, conversion, carry loads, the tile loop of the thread's role
— compute thread, load warp, store warp — and the epilogue; `Stage.lean`). `bar.sync 0` is
the barrier of the whole thread block and `bar.sync 8, 128` the *named barrier* of the 128
compute threads; `bar0Before X (g, k)` counts the thread's `bar.sync 0` before event `k`. An
*mbarrier* is one of the eleven memory-barrier objects of a block (`Protocol.Bar`); an event
*names* an mbarrier when it arrives on it, polls it, initializes it or issues a tensor load that
completes on it (`Protocol.MbarOf`). *Undefined behaviour* is an event of kind `.ub`.

**Method.** An event that is not undefined behaviour is fired from a followed state, which is
in a stage and at the event's instruction (`event_site`, from the chain's `event_stage`). The
kind of the event decides the kind of site it was fired at (`Ref/Kinds`), hence a set of
instructions; the instruction decides the stage (`Sites.lean: Stage.of_pc_*`) and the number
of earlier `bar.sync 0` (`Stage.bar0`). So most cases need no fact of a phase at all:

* a barrier event is at one of the nine `bar.sync 0` instructions, where its event is
  `bar.sync 0` (`Ref.bar0_event`) and its ordinal is the number of those instructions below it,
  or at instruction 2913, which is in the Compute phase (`bar_event`);
* an initialization is fired in the startup phase (`init_startup`); an event that names an
  mbarrier in the startup phase or in a tile loop (`mbarOf_pc`); a tensor load in the startup
  phase or the load leader's loop; a tensor store in the store leader's loop or the epilogue;
  the `ret` in the epilogue.

A field about counts over a thread's whole trace is proved from the event that would be one
too many (`bar0_le`, `bar8_le`, `full_issues_thread`): that event is fired from a followed
state whatever happens after it, so no statement about the thread's last state is needed.

**What the phases give.** Startup: `Startup/Contract.lean` (`init_ev_startup`,
`init_once_startup`, `init_done_startup`, `use_ev_startup`, `state_polled_startup`) and
`issue_startup`. Producer: `producer_good` and `issue_shape` (the closed form of each event
and the ledger of loads). Epilogue: `store_wait`. Compute: the exit ledger (`compute_out`)
and the two fields of `ComputeOwes`. Store: the two fields of `StoreOwes`. The two `Owes`
structures are proved in `FactsAOwes.lean` from the export files of the two phases.

**The fields.**

| contract field | lemma | from |
|---|---|---|
| `BarFacts.shape`, `bar0_pc`, `bar8_pc` | `bar_shape`, `bar0_pc`, `bar8_pc` | `bar_event` |
| `BarFacts.bar0_le`, `bar8_le` | `bar0_le`, `bar8_le` | the event one too many |
| `BarFacts.bar0_exit` | `bar0_exit` | `Stage.bar0` at the `ret`, the `ret` is last |
| `BarFacts.bar8_exit` | `bar8_exit` | `bar8_le`, the Compute phase's exit ledger |
| `BarFacts.sched` | `bar_sched` | `isBar_split`, `bar_event`, the exit ledger |
| `InitFacts.init_ev`, `init_once`, `init_done` | same names | the startup's exports |
| `InitFacts.use_ev` | `use_ev` | `mbarOf_pc`, then startup, Producer, the two `Owes` |
| `LifeFacts.store_wait` | `store_wait` | `StoreOwes.store_wait`, `Epilogue.store_wait` |
| `LifeFacts.state_polled` | `state_polled` | `Startup.state_polled_startup` |
| `LifeFacts.full_issues` | `full_issues_thread` | `Startup.issue_startup`, `issue_shape` |
| `LifeFacts.full_polled` | `full_polled_thread` | the Compute phase's exit ledger |

`barFacts_of`, `initFacts_of`, `lifeFacts_of` at the end are the three structures. Everything
here is in the namespace `Assembly.FactsA`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.FactsA
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### What the Compute phase and the Store phase still owe -/

/-- **What group A needs from the Compute phase** (instructions 2106 to 2944), each field for
an event `k` of a thread `g` at a followed state `s` with the phase's invariant. -/
structure ComputeOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- A barrier event at the instruction of the named barrier (2913) is `bar.sync 8, 128`, and
  the thread has made fewer named barriers before it than its sequence has tiles. -/
  bar8 : ∀ {g j0 k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D},
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ → s.site.pc = 2913 →
      id = 8 ∧ cnt = some 128 ∧ mode = .sync ∧
        ((X.tr g).take k).countP (Execution.isBarId 8) < Compute.tilesOf P g
  /-- An event that names an mbarrier names one of the eleven mbarriers of the thread's
  block. -/
  mbar : ∀ {g j0 k : Nat} {e : Event} {m : Loc} {s : D},
    At (code L) X g k s → Compute.Inv P L X g j0 k s → X.get (g, k) = some e →
    Protocol.MbarOf e m → ∃ b : Bar, m = b.loc L (g / L.block)

/-- **What group A needs from the Store phase** (instructions 2945 to 3112), each field for an
event `k` of a thread `g` at a followed state `s` with the phase's invariant. -/
structure StoreOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- An event that names an mbarrier names one of the eleven mbarriers of the thread's
  block. -/
  mbar : ∀ {g k : Nat} {e : Event} {m : Loc} {s : D},
    At (code L) X g k s → Store.Inv P X g k s → X.get (g, k) = some e →
    Protocol.MbarOf e m → ∃ b : Bar, m = b.loc L (g / L.block)
  /-- Between a tensor store of the phase and a later followed state with the phase's exit
  condition, the thread executes a `.read` bulk-group wait that covers the store. -/
  store_wait : ∀ {g k0 k j pc al : Nat} {sp : TensorStore.Spec} {s0 s sj : D},
    At (code L) X g k0 s0 → Store.In P X g k0 s0 → k0 ≤ k →
    X.get (g, k) = some ⟨pc, .tensorStore al sp⟩ →
    At (code L) X g k s → Store.Inv P X g k s →
    At (code L) X g j sj → Store.Out P X g j sj →
      ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w)

/-! ### Small facts about lists, instructions and roles -/

/-- A class of events that is the disjoint union of two classes on a list is counted by the
sum of their counts. -/
theorem countP_split {l : List Event} {p q r : Event → Bool}
    (h : ∀ x ∈ l, (if p x then 1 else 0) = (if q x then 1 else 0) + (if r x then 1 else 0)) :
    l.countP p = l.countP q + l.countP r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.countP_cons]
    omega

/-- The `bar.sync 0` instruction with `n` of the nine below it is the `n`-th. -/
theorem bar0Pcs_idx : ∀ pc ∈ bar0Pcs, bar0Pcs[(bar0Pcs.filter (· < pc)).length]? = some pc := by
  decide

/-- An event of the class "`bar.sync` of barrier `id`" is such a barrier event. -/
theorem isBarId_form {id : Nat} {e : Event} (h : Execution.isBarId id e = true) :
    ∃ pc cnt m, e = ⟨pc, .bar id cnt m⟩ := NamedBar.isBarId_form h

/-- A barrier publishes after at most two `bar.sync 0` of its initializing thread. -/
theorem gen_le (b : Bar) : b.gen ≤ 2 := by cases b <;> simp [Bar.gen]

/-- The tile count of the block of a thread, in the protocol layer's and in the reference
layer's notation. -/
theorem ctaTiles_eq (hpre : Pre P L mem0) (g : Nat) :
    ctaTiles P (g / L.block) = Compute.tilesOf P g := by
  rw [hpre.block]
  rfl

/-- The initializations are at instructions of the startup. -/
theorem mbarInit_pc : ∀ j, (Site.mbarInit j).pc ≤ 384 := by decide

/-- The polls are at instructions of the startup or of a tile loop. -/
theorem mbarWait_pc : ∀ j,
    (Site.mbarWait j).pc ≤ 384 ∨ (1402 < (Site.mbarWait j).pc ∧ (Site.mbarWait j).pc ≤ 3112) := by
  decide

/-- The arrivals are at instructions of the startup or of a tile loop. -/
theorem mbarArrive_pc : ∀ j, (Site.mbarArrive j).pc ≤ 384 ∨
    (1402 < (Site.mbarArrive j).pc ∧ (Site.mbarArrive j).pc ≤ 3112) := by
  decide

/-- The tensor loads are at instructions of the startup or of the load leader's loop. -/
theorem tensorLoad_pc : ∀ j : Fin 258, j.val < firstStoreCopy → (Site.tensorCopy j).pc ≤ 384 ∨
    (1402 < (Site.tensorCopy j).pc ∧ (Site.tensorCopy j).pc ≤ 2105) := by
  decide +kernel

/-- The tensor stores are at instructions of the store leader's loop or of the epilogue. -/
theorem tensorStore_pc : ∀ j : Fin 258, firstStoreCopy ≤ j.val →
    2944 < (Site.tensorCopy j).pc := by
  decide +kernel

/-! ### An event, its state and its phase -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The state before an event that is not undefined behaviour**: it is followed, in a stage,
no undefined-behaviour event precedes it, and it is at the event's instruction. -/
theorem event_site {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hne : ∀ f, e.kind ≠ .ub f) :
    ∃ s, At (code L) X g k s ∧ Stage P L X g k s ∧ NoUb X g k ∧ s.site.pc = e.pc := by
  obtain ⟨s, hs, hst, hub⟩ := event_stage hpre hX he hne
  exact ⟨s, hs, hst, hub, (Frame.event_pc (sounds hpre) hX he hs).symm⟩

/-! ### The barriers (`Protocol.BarFacts`) -/

/-- **Every barrier event**: `bar.sync 0` at the instruction of its ordinal among the nine, or
the named barrier `bar.sync 8, 128` of a compute thread at instruction 2913, after six
`bar.sync 0` and fewer named barriers than the block has tiles. -/
theorem bar_event (hC : ComputeOwes P L X) {k pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    mode = .sync ∧
      ((id = 0 ∧ cnt = none ∧ bar0Pcs[bar0Before X (g, k)]? = some pc) ∨
        (id = 8 ∧ cnt = some 128 ∧ pc = 2913 ∧ tid g < 128 ∧ bar0Before X (g, k) = 6 ∧
          ((X.tr g).take k).countP (Execution.isBarId 8) < ctaTiles P (g / L.block))) := by
  obtain ⟨s, hs, hst, hub, hpc⟩ := event_site hpre hX he (fun f h => by cases h)
  have hpc' : s.site.pc = pc := hpc
  have hb0 := hst.bar0 hub
  obtain ⟨-, -, h0 | h8⟩ := bar_site_pc (sounds hpre) hX he hs rfl
  · have hev := bar0_event (sounds hpre) hX he hs h0
    injection hev with h1 h2
    injection h2 with h3 h4 h5
    refine ⟨h5, .inl ⟨h3, h4, ?_⟩⟩
    rw [bar0Before_eq, hb0, hpc']
    exact bar0Pcs_idx pc (hpc' ▸ h0)
  · obtain ⟨hr, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute (by omega) (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hC.bar8 hs hI he h8
    have hb : bar0Before X (g, k) = 6 := by
      rw [bar0Before_eq, hb0, h8]
      rfl
    exact ⟨h3, .inr ⟨h1, h2, by omega, hr, hb, by rw [ctaTiles_eq hpre]; exact h4⟩⟩

/-- `BarFacts.shape`. -/
theorem bar_shape (hC : ComputeOwes P L X) {k pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    mode = .sync ∧ ((id = 0 ∧ cnt = none) ∨ (id = 8 ∧ cnt = some 128 ∧ g % L.block < 128)) := by
  obtain ⟨hm, ⟨h1, h2, -⟩ | ⟨h1, h2, -, h3, -⟩⟩ := bar_event hpre hX hC he
  · exact ⟨hm, .inl ⟨h1, h2⟩⟩
  · exact ⟨hm, .inr ⟨h1, h2, by rw [block_mod hpre]; exact h3⟩⟩

/-- `BarFacts.bar0_pc`. -/
theorem bar0_pc (hC : ComputeOwes P L X) {k pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) :
    bar0Pcs[bar0Before X (g, k)]? = some pc := by
  obtain ⟨-, ⟨-, -, h⟩ | ⟨h, -⟩⟩ := bar_event hpre hX hC he
  · exact h
  · cases h

/-- `BarFacts.bar8_pc`. -/
theorem bar8_pc (hC : ComputeOwes P L X) {k pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 8 cnt mode⟩) : pc = 2913 := by
  obtain ⟨-, ⟨h, -⟩ | ⟨-, -, h, -⟩⟩ := bar_event hpre hX hC he
  · cases h
  · exact h

/-- `BarFacts.bar0_le`: a tenth `bar.sync 0` would be at the tenth of nine instructions. -/
theorem bar0_le (hC : ComputeOwes P L X) : (X.tr g).countP (Execution.isBarId 0) ≤ 9 := by
  by_contra h
  have h' : 9 + 1 ≤ ((X.tr g).take (X.tr g).length).countP (Execution.isBarId 0) := by
    rw [List.take_length]
    omega
  obtain ⟨j, e, -, he, hp, hc⟩ := V5.Core.exists_nthEv h'
  obtain ⟨pc, cnt, mode, rfl⟩ := isBarId_form hp
  have h9 := bar0_pc hpre hX hC he
  rw [show bar0Before X (g, j) = 9 from hc] at h9
  simp [bar0Pcs] at h9

/-- `BarFacts.bar0_exit`: the `ret` is after the ninth `bar.sync 0`, and it is the thread's
last event. -/
theorem bar0_exit {j pc : Nat} (he : X.get (g, j) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 0) = 9 := by
  obtain ⟨s, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨-, hpc⟩ := exit_site_pc (sounds hpre) hX he hs rfl
  have hb := hst.bar0 hub
  rw [hpc] at hb
  have hlen := Execution.exit_last hX (Frame.lt_of_get hX he) he
  have h1 := Frame.countP_take_succ_ite (Execution.isBarId 0) he
  rw [hlen, List.take_length, hb] at h1
  exact h1

/-- `BarFacts.bar8_le`: one more named barrier than the block has tiles would be made after
as many named barriers as the block has tiles. -/
theorem bar8_le (hC : ComputeOwes P L X) :
    (X.tr g).countP (Execution.isBarId 8) ≤ ctaTiles P (g / L.block) := by
  by_contra h
  have h' : ctaTiles P (g / L.block) + 1 ≤
      ((X.tr g).take (X.tr g).length).countP (Execution.isBarId 8) := by
    rw [List.take_length]
    omega
  obtain ⟨j, e, -, he, hp, hc⟩ := V5.Core.exists_nthEv h'
  obtain ⟨pc, cnt, mode, rfl⟩ := isBarId_form hp
  obtain ⟨-, ⟨h0, -⟩ | ⟨-, -, -, -, -, hlt⟩⟩ := bar_event hpre hX hC he
  · cases h0
  · omega

omit hpre hX in
/-- The ledger at the exit of the Compute phase: one named barrier per tile, and one
successful poll of `loadFull st` per use of load stage `st`. -/
theorem compute_out {j0 k : Nat} {s : D} (ho : Compute.Out P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 8) = Compute.tilesOf P g ∧
      ∀ st : Fin 3, okPolls ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k) =
        uses 3 (Compute.tilesOf P g) st.val := by
  obtain ⟨-, hl, -⟩ := ho
  refine ⟨congrArg Compute.Led.bar8 hl, fun st => ?_⟩
  fin_cases st
  · exact congrArg Compute.Led.pf0 hl
  · exact congrArg Compute.Led.pf1 hl
  · exact congrArg Compute.Led.pf2 hl

omit hpre hX in
/-- A compute thread in the epilogue left the Compute phase at the epilogue's entry. -/
theorem tileDone_compute {j0 : Nat} {s0 : D} (h : TileDone P L X g j0 s0) (hc : tid g < 128) :
    ∃ j1, Compute.Out P L X g j1 j0 s0 := by
  obtain ⟨j1, s1, -, -, ⟨-, -, ho, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩⟩ := h.entry
  · exact ⟨j1, ho⟩
  · have := (warp_eq4_iff g).mp hw
    omega
  · have := (warp_eq5_iff g).mp hw
    omega

/-- `BarFacts.bar8_exit`: at most one named barrier per tile, and at the entry of the
epilogue the compute thread had made one per tile. -/
theorem bar8_exit (hC : ComputeOwes P L X) {j pc : Nat} (hc : g % L.block < 128)
    (he : X.get (g, j) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 8) = ctaTiles P (g / L.block) := by
  refine le_antisymm (bar8_le hpre hX hC) ?_
  obtain ⟨s, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨-, hpc⟩ := exit_site_pc (sounds hpre) hX he hs rfl
  obtain ⟨j0, s0, past, -, -, -⟩ := hst.of_pc_epilogue (by omega) (.inl hub)
  obtain ⟨j1, ho⟩ := tileDone_compute past (by rw [← block_mod hpre]; exact hc)
  rw [ctaTiles_eq hpre, ← (compute_out ho).1]
  exact (List.take_sublist _ _).countP_le

/-- **The barrier events of a thread are those on barrier 0 and those on barrier 8.** -/
theorem isBar_split (hC : ComputeOwes P L X) (k : Nat) :
    ((X.tr g).take k).countP Execution.isBar =
      bar0Before X (g, k) + ((X.tr g).take k).countP (Execution.isBarId 8) := by
  rw [bar0Before_eq]
  refine countP_split fun x hx => ?_
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_mem_take hx)
  obtain ⟨pc, kd⟩ := x
  cases kd <;> try rfl
  rename_i id cnt mode
  have hi' : X.get (g, i) = some ⟨pc, .bar id cnt mode⟩ := hi
  obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := bar_event hpre hX hC hi' <;> rfl

omit hpre hX in
/-- A `bar.sync 0` instruction with at least six of the nine below it is one of the
epilogue. -/
theorem bar0Pcs_late {n pc : Nat} (h : bar0Pcs[n]? = some pc) (h6 : 6 ≤ n) : 3113 ≤ pc := by
  have hn : n < 9 := (List.getElem?_eq_some_iff.mp h).1
  interval_cases n <;> simp [bar0Pcs] at h <;> omega

/-- `BarFacts.sched`. The barrier events before a barrier event are `bar.sync 0` and named
barriers. A named barrier is made after six `bar.sync 0`, so before one of the first six
`bar.sync 0` there is none; a later `bar.sync 0` is in the epilogue, where a compute thread has
made all its named barriers; and a named barrier comes after six `bar.sync 0` and fewer named
barriers than the block has tiles. -/
theorem bar_sched (hC : ComputeOwes P L X) {k pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    (id, cnt, mode) = barSched (decide (g % L.block < 128)) (ctaTiles P (g / L.block))
      (((X.tr g).take k).countP Execution.isBar) := by
  rw [isBar_split hpre hX hC k]
  obtain ⟨hm, ⟨h1, h2, h3⟩ | ⟨h1, h2, -, h3, h4, h5⟩⟩ := bar_event hpre hX hC he
  · subst hm h1 h2
    unfold barSched
    split
    case isFalse => rfl
    rename_i hcond
    exfalso
    obtain ⟨hc, h6, hT⟩ := hcond
    have hc' : tid g < 128 := by
      rw [← block_mod hpre]
      exact of_decide_eq_true hc
    by_cases h5 : bar0Before X (g, k) ≤ 5
    · have h8 : ((X.tr g).take k).countP (Execution.isBarId 8) = 0 := by
        by_contra hne
        obtain ⟨i, e, hik, hei, hp, -⟩ := V5.Core.exists_nthEv (n := 0)
          (show 0 + 1 ≤ ((X.tr g).take k).countP (Execution.isBarId 8) by omega)
        obtain ⟨pc', cnt', mode', rfl⟩ := isBarId_form hp
        obtain ⟨-, ⟨h0, -⟩ | ⟨-, -, -, -, hb, -⟩⟩ := bar_event hpre hX hC hei
        · cases h0
        · have := V5.Core.countP_take_mono (Execution.isBarId 0) (X.tr g) (Nat.le_of_lt hik)
          rw [bar0Before_eq] at hb h5
          omega
      omega
    · obtain ⟨s, hs, hst, hub, hpc⟩ := event_site hpre hX he (fun f h => by cases h)
      have hpc' : s.site.pc = pc := hpc
      have hlate := bar0Pcs_late h3 (by omega)
      obtain ⟨j0, s0, past, hj, -, -⟩ := hst.of_pc_epilogue (by omega) (.inl hub)
      obtain ⟨j1, ho⟩ := tileDone_compute past hc'
      have h8 := (compute_out ho).1
      have := V5.Core.countP_take_mono (Execution.isBarId 8) (X.tr g) hj
      rw [ctaTiles_eq hpre] at hT
      omega
  · subst hm h1 h2
    unfold barSched
    split
    case isTrue => rfl
    rename_i hcond
    exact absurd ⟨decide_eq_true (by rw [block_mod hpre]; exact h3), by omega, by omega⟩ hcond

/-! ### Initialization and use of the mbarriers (`Protocol.InitFacts`) -/

/-- An initialization is fired at a state of the startup phase. -/
theorem init_startup {k pc n : Nat} {m : Loc} (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩) :
    ∃ s, At (code L) X g k s ∧ Startup.InvE P X g k s := by
  obtain ⟨s, hs, hst, -, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨j, hj⟩ := mbInit_site (sounds hpre) hX he hs rfl
  exact ⟨s, hs, hst.of_pc_startup (by rw [hj]; have := mbarInit_pc j; omega)⟩

/-- `InitFacts.init_ev`. -/
theorem init_ev {k pc n : Nat} {m : Loc} (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧ n = b.count ∧ g = b.owner L (g / L.block) ∧
      bar0Before X (g, k) = b.gen := by
  obtain ⟨s, hs, hI⟩ := init_startup hpre hX he
  exact (Startup.init_ev_startup hpre hX (Frame.lt_of_get hX he) he hs).resolve_right
    hI.inv.not_left

/-- `InitFacts.init_once`. -/
theorem init_once {k k' pc pc' n n' : Nat} {m : Loc}
    (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩)
    (he' : X.get (g, k') = some ⟨pc', .mbInit m n'⟩) : k = k' := by
  obtain ⟨s, hs, hI⟩ := init_startup hpre hX he
  obtain ⟨s', hs', hI'⟩ := init_startup hpre hX he'
  rcases Startup.init_once_startup hpre hX (Frame.lt_of_get hX he) he he' hs hs' with h | h | h
  · exact h
  · exact absurd h hI.inv.not_left
  · exact absurd h hI'.inv.not_left

/-- `InitFacts.init_done`: a `bar.sync 0` with at most two earlier ones is fired in the
startup phase. -/
theorem init_done {c k pc : Nat} {cnt : Option Nat} {mode : BarMode} (b : Bar)
    (he : X.get (b.owner L c, k) = some ⟨pc, .bar 0 cnt mode⟩)
    (hb : bar0Before X (b.owner L c, k) = b.gen) :
    ∃ j pcj, j < k ∧ X.get (b.owner L c, j) = some ⟨pcj, .mbInit (b.loc L c) b.count⟩ := by
  obtain ⟨s, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hst.bar0_bounds hub
  have hg2 := gen_le b
  have hb' := hb
  rw [bar0Before_eq] at hb'
  have hlt : s.site.pc < 387 := by
    rcases hst.pc_cases with h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h <;> omega
  have hI := hst.of_pc_startup hlt
  exact (Startup.init_done_startup hpre hX (Frame.lt_of_get hX he) b rfl he hb hs).resolve_right
    hI.inv.not_left

/-- **An event that names an mbarrier is fired at an instruction of the startup or of a tile
loop**: such an event is an arrival, a poll, an initialization or the issue of a tensor
load. -/
theorem mbarOf_pc {k : Nat} {e : Event} {m : Loc} {s : D} (he : X.get (g, k) = some e)
    (hs : At (code L) X g k s) (hm : Protocol.MbarOf e m) :
    s.site.pc ≤ 384 ∨ (1402 < s.site.pc ∧ s.site.pc ≤ 3112) := by
  have hf := site_fires (sounds hpre) hX he hs
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | arrive m' tx c rel sc =>
    obtain ⟨j, hj⟩ := arrive_site (sounds hpre) hX he hs rfl
    rw [hj]
    exact mbarArrive_pc j
  | wait m' q ok acq sc =>
    obtain ⟨j, hj⟩ := wait_site (sounds hpre) hX he hs rfl
    rw [hj]
    exact mbarWait_pc j
  | mbInit m' n =>
    obtain ⟨j, hj⟩ := mbInit_site (sounds hpre) hX he hs rfl
    rw [hj]
    exact .inl (mbarInit_pc j)
  | tensorIssue al sp =>
    obtain ⟨j, hj, hlt⟩ := tensorIssue_site (sounds hpre) hX he hs rfl
    rw [hj]
    rcases tensorLoad_pc j hlt with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, by omega⟩
  | _ =>
    first
      | exact hm.elim
      | (exfalso; revert hf; generalize s.site.kind = κ; cases κ <;> simp [firedAt])

/-- An event of the Producer phase that names an mbarrier names one of the thread's block. -/
theorem producer_mbar (hg : g < L.threads) (hw : warp g = 4) {k : Nat} {e : Event} {m : Loc}
    {s : D} (he : X.get (g, k) = some e) (hs : At (code L) X g k s)
    (hI : Producer.Inv P L X g k s) (hm : Protocol.MbarOf e m) :
    ∃ b : Bar, m = b.loc L (g / L.block) := by
  obtain ⟨pos, w, p, x, -, hr, hl, hev, -⟩ := Producer.producer_good hpre hX hg hw he hs hI
  obtain ⟨pc, kd⟩ := e
  cases pos with
  | entry => cases hev; exact hm.elim
  | poll c u =>
    obtain ⟨ok, h⟩ := id hev
    cases h
    exact ⟨.loadEmpty (Producer.stage (Producer.tile c u)), hm⟩
  | arrive c u =>
    cases id hev
    exact ⟨.loadFull (Producer.stage (Producer.tile c u)), hm⟩
  | load c u i =>
    cases id hev
    refine ⟨.loadFull (Producer.stage (Producer.tile c u)), ?_⟩
    rw [← show (Producer.tileLoad P L g (Producer.tile c u) i.val).mbar = m from hm,
      Producer.tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre]
  | tail j =>
    obtain ⟨ok, h⟩ := id hev
    cases h
    exact ⟨.loadEmpty (Producer.stage (Producer.tilesOf P g + j.val)), hm⟩

/-- `InitFacts.use_ev`. In the startup phase it is the phase's export; an event of a tile loop
that names an mbarrier names one of the thread's block and comes after six `bar.sync 0`, more
than any mbarrier needs to be published. -/
theorem use_ev (hC : ComputeOwes P L X) (hS : StoreOwes P L X) {k : Nat} {e : Event} {m : Loc}
    (he : X.get (g, k) = some e) (hm : Protocol.MbarOf e m) (hni : ∀ n, e.kind ≠ .mbInit m n) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧
      (b.gen + 1 ≤ bar0Before X (g, k) ∨
        g = b.owner L (g / L.block) ∧
          ∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj, .mbInit m b.count⟩) := by
  have hg := Frame.lt_of_get hX he
  have hne : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    cases hk
    exact hm.elim
  obtain ⟨s, hs, hst, hub, -⟩ := event_site hpre hX he hne
  rcases mbarOf_pc hpre hX he hs hm with hlo | ⟨h1, h2⟩
  · have hI := hst.of_pc_startup (by omega)
    exact (Startup.use_ev_startup hpre hX hg he hs hm hni).resolve_right hI.inv.not_left
  · have hb6 : bar0Before X (g, k) = 6 := by
      rw [bar0Before_eq]
      exact (hst.bar0_bounds hub).2.2.2.2.1 h1 (by omega)
    suffices h : ∃ b : Bar, m = b.loc L (g / L.block) by
      obtain ⟨b, hb⟩ := h
      exact ⟨b, hb, .inl (by have := gen_le b; omega)⟩
    by_cases hp : s.site.pc ≤ 2105
    · obtain ⟨hw, j0, s0, -, -, -, hI⟩ := hst.of_pc_producer h1 hp
      exact producer_mbar hpre hX hg hw he hs hI hm
    · by_cases hc : s.site.pc ≤ 2944
      · obtain ⟨hr, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute (by omega) hc
        exact hC.mbar hs hI he hm
      · obtain ⟨hw, j0, s0, -, -, -, hI, -⟩ := hst.of_pc_store (by omega) h2
        exact hS.mbar hs (hI hub) he hm

/-! ### Lifetimes (`Protocol.LifeFacts`) -/

/-- `LifeFacts.store_wait`. A tensor store is one of the store leader's loop or one of the
epilogue. In the epilogue the group wait of instruction 3833 follows it; in the loop the group
wait of its tile follows it before the loop's exit, which is before the thread's `ret`. -/
theorem store_wait (hS : StoreOwes P L X) {k j pc al pcx : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hx : X.get (g, j) = some ⟨pcx, .exit⟩) :
    ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨i, hi, h226⟩ := tensorStore_site (sounds hpre) hX he hs rfl
  have hlo : 2944 < s.site.pc := by
    rw [hi]
    exact tensorStore_pc i h226
  by_cases hp : s.site.pc ≤ 3112
  · obtain ⟨hw, j1, s1, past1, hj1, hin, hI, -⟩ := hst.of_pc_store hlo hp
    obtain ⟨sx, hsx, hstx, hubx, -⟩ := event_site hpre hX hx (fun f h => by cases h)
    obtain ⟨-, hpcx⟩ := exit_site_pc (sounds hpre) hX hx hsx rfl
    obtain ⟨j0, s0, past, hj0, -, -⟩ := hstx.of_pc_epilogue (by omega) (.inl hubx)
    have h5 := (warp_eq5_iff g).mp hw
    obtain ⟨j2, s2, -, -, ⟨hc, -⟩ | ⟨hw4, -⟩ | ⟨-, -, hout, -⟩⟩ := past.entry
    · omega
    · have := (warp_eq4_iff g).mp hw4
      omega
    · obtain ⟨w, h1, h2, h3⟩ := hS.store_wait past1.state hin hj1 he hs (hI hub) past.state hout
      exact ⟨w, h1, by omega, h3⟩
  · obtain ⟨j0, s0, past, hj0, -, -⟩ := hst.of_pc_epilogue (by omega) (.inl hub)
    exact Epilogue.store_wait hpre hX hg ⟨s0, past.state, past.into⟩ hj0 he hx

/-- `LifeFacts.state_polled`: the startup's export, at the followed state of the `ret`. -/
theorem state_polled {j pcx : Nat} (he : X.get (g, j) = some ⟨pcx, .exit⟩) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j) := by
  obtain ⟨s, hs, -⟩ := event_site hpre hX he (fun f h => by cases h)
  exact Startup.state_polled_startup hpre hX (Frame.lt_of_get hX he) he hs

/-- **A thread issues at most 70 loads on `loadFull st` of its block for each use of load
stage `st`** (`LifeFacts.full_issues` for every thread). One load more would be issued after
`70 * uses` loads on that mbarrier; a load of the startup completes on the state mbarrier, and
a load of the Producer phase on `loadFull` of the stage of a tile `tt` below the tile count,
after `70 * (tt / 3) + i` loads on it, which is less than `70 * uses`. -/
theorem full_issues_thread (st : Fin 3) :
    (X.tr g).countP (issuesTo ((Bar.loadFull st).loc L (g / L.block))) ≤
      70 * uses 3 (ctaTiles P (g / L.block)) st := by
  by_contra h
  have h' : 70 * uses 3 (ctaTiles P (g / L.block)) st + 1 ≤
      ((X.tr g).take (X.tr g).length).countP
        (issuesTo ((Bar.loadFull st).loc L (g / L.block))) := by
    rw [List.take_length]
    omega
  obtain ⟨i, e, -, he, hp, hcnt⟩ := V5.Core.exists_nthEv h'
  obtain ⟨pc, kd⟩ := e
  cases kd <;> try cases hp
  rename_i al sp
  have hmb : sp.mbar = (Bar.loadFull st).loc L (g / L.block) := of_decide_eq_true hp
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨j, hj, hlt⟩ := tensorIssue_site (sounds hpre) hX he hs rfl
  rcases tensorLoad_pc j hlt with hlo | ⟨h1, h2⟩
  · have hI := hst.of_pc_startup (by rw [hj]; omega)
    obtain ⟨q, -, -, rfl, -⟩ :=
      (Startup.issue_startup hpre hX hg he hs).resolve_right hI.inv.not_left
    have hlt3 := st.isLt
    simp only [Startup.stateSpec, loadSpec_mbar, Bar.loc, Bar.off, Loc.mk.injEq,
      hpre.sharedBase, true_and] at hmb
    omega
  · obtain ⟨hw, j0, s0, -, -, -, hI⟩ :=
      hst.of_pc_producer (by rw [hj]; exact h1) (by rw [hj]; exact h2)
    obtain ⟨pos, w, p, x, -, hr, hl, hev, -⟩ := Producer.producer_good hpre hX hg hw he hs hI
    obtain ⟨tt, ii, htt, hii, -, -, rfl, -, hcount, -⟩ := Producer.issue_shape hr hl hev
    have hm2 : (Producer.tileLoad P L g tt ii).mbar =
        (Bar.loadFull (Producer.stage tt)).loc L (g / L.block) := by
      rw [Producer.tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre]
    obtain ⟨hbar, -⟩ := Bar.loc_inj (hm2.symm.trans hmb)
    injection hbar with hstage
    subst hstage
    have hcount' : ((X.tr g).take i).countP
        (issuesTo ((Bar.loadFull (Producer.stage tt)).loc L (g / L.block))) =
          70 * (tt / 3) + ii := hcount
    have hu := div_lt_uses (n := 3) (by decide)
      (show tt < ctaTiles P (g / L.block) by rw [ctaTiles_eq hpre]; exact htt)
    have hval : (Producer.stage tt).val = tt % 3 := rfl
    rw [hcnt, hval] at hcount'
    have := Nat.mul_le_mul_left 70 (Nat.succ_le_of_lt hu)
    omega

/-- **A compute thread that exits has polled `loadFull st` of its block successfully once for
each use of load stage `st`** (`LifeFacts.full_polled` for a thread): the ledger of the Compute
phase's exit, which is before the `ret`. -/
theorem full_polled_thread {j pcx : Nat} (st : Fin 3) (hc : tid g < 128)
    (he : X.get (g, j) = some ⟨pcx, .exit⟩) :
    uses 3 (ctaTiles P (g / L.block)) st ≤
      okPolls ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take j) := by
  obtain ⟨d, hs, hst, hub, -⟩ := event_site hpre hX he (fun f h => by cases h)
  obtain ⟨-, hpc⟩ := exit_site_pc (sounds hpre) hX he hs rfl
  obtain ⟨j0, s0, past, hj, -, -⟩ := hst.of_pc_epilogue (by omega) (.inl hub)
  obtain ⟨j1, ho⟩ := tileDone_compute past hc
  rw [ctaTiles_eq hpre, ← (compute_out ho).2 st]
  exact V5.Core.countP_take_mono _ _ hj

/-! ### The three contracts, from what is owed -/

/-- **`Protocol.BarFacts`**, given the Compute phase's share. -/
theorem barFacts_of (hC : ComputeOwes P L X) : BarFacts L X (ctaTiles P) where
  shape := fun _ he => bar_shape hpre hX hC he
  bar0_le := fun _ => bar0_le hpre hX hC
  bar0_exit := fun _ he => bar0_exit hpre hX he
  bar0_pc := fun _ he => bar0_pc hpre hX hC he
  bar8_pc := fun _ he => bar8_pc hpre hX hC he
  bar8_le := fun _ _ => bar8_le hpre hX hC
  bar8_exit := fun _ hc he => bar8_exit hpre hX hC hc he
  sched := fun _ he => bar_sched hpre hX hC he

/-- **`Protocol.InitFacts`**, given the shares of the Compute phase and the Store phase. -/
theorem initFacts_of (hC : ComputeOwes P L X) (hS : StoreOwes P L X) : InitFacts L X where
  init_ev := fun _ he => init_ev hpre hX he
  init_once := fun he he' => init_once hpre hX he he'
  init_done := fun b _ he hb => init_done hpre hX b he hb
  use_ev := fun _ he hm hni => use_ev hpre hX hC hS he hm hni

/-- **`Protocol.LifeFacts`**, given the Store phase's share. -/
theorem lifeFacts_of (hS : StoreOwes P L X) : LifeFacts L X (ctaTiles P) where
  store_wait := fun he hx => store_wait hpre hX hS he hx
  state_polled := fun _ he => state_polled hpre hX he
  full_issues := fun {c} st _ => by
    have h := full_issues_thread hpre hX (g := loadLeader L c) st
    rwa [show loadLeader L c / L.block = c from thr_div hpre.block (by decide)] at h
  full_polled := fun {c j pcx} st a _ he => by
    have ha := a.isLt
    have ht : tid (computeThread L c a) < 128 := by
      rw [← block_mod hpre, computeThread, thr_mod hpre.block (by omega)]
      exact ha
    have h := full_polled_thread hpre hX st ht he
    rwa [computeThread_div hpre.block a] at h

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.FactsA

end
end

section

public section

/-!
# The rings and the state copy: four contracts of the protocol layer, from the phases

The protocol layer (`Proof/Protocol/`) proves the synchronization of the kernel from "thread
facts": statements about the events of one thread (who arrives on which memory barrier, with
which count and after which earlier events). This file proves four of its seven structures of
thread facts for every consistent execution of the kernel, from the exports of the phases of
the reference layer and ONE structure of facts about the Compute phase (`ComputeOwes`, stated
here in that phase's vocabulary and proved in `FactsBOwes.lean` from the phase's export file):

* `loadFacts_of : Protocol.LoadFacts L X` (`Protocol/LoadRing.lean`): the load pipeline;
* `storeFacts_of : Protocol.StoreFacts L X` (`Protocol/StoreRing.lean`): the store pipeline;
* `stateFacts_of : Protocol.StateFacts L X` (`Protocol/StateBar.lean`): the barrier of the
  load of the initial state;
* `stateAccFacts_of : Protocol.StateAccFacts L X` (`Protocol/Regions.lean`): who touches the
  bfloat16 copy of the state;
* `facts_of : Protocol.Facts P L X` (`Protocol/Export.lean`): the seven structures together,
  from these four and the three of `FactsA.lean`.

Everything is in the namespace `Ref.Assembly.FactsB`; the final theorems (`loadFacts`,
`storeFacts`, `stateFacts`, `stateAccFacts`, without the hypothesis `ComputeOwes`) are in
`FactsB.lean`.

**Words.** An *mbarrier* is one of the eleven 8-byte synchronization objects of a thread block
(`Protocol.Bar`); a *poll* is an `mbarrier.try_wait`; a *tensor load* (*tensor store*) is an
asynchronous copy of the copy engine from global to shared memory (from shared to global). A
*followed state* of thread `g` at position `k` is the state of the thread's machine before the
thread's `k`-th event (`At (code L) X g k s`). The *phases* of a thread's run are the startup,
the Conversion, the CarryLoad, one of the three tile loops (Compute for a compute thread,
Producer for the load warp, Store for the store warp) and the epilogue; `Stage P L X g k s`
(`Stage.lean`) says which one a followed state is in, with that phase's invariant. The *union
region* is the part of a block's shared memory that the copy engine and the threads share
(`Protocol.InUnion`); `state_acc` is the part before it (`Protocol.InStateAcc`).

**Method.** Every field is about an event of a kind other than undefined behaviour. Such an
event fires from a followed state (`staged`, from the chain's `event_stage`), which is in one
of the seven phases; the phase's exported theorems say what the event is. This is done once
per KIND of event, not once per field:

* `arrive_fact`: an arrival on an mbarrier names one of the eleven mbarriers of the thread's
  own block; `ArriveFact` says, per mbarrier, who the thread is, the operands and the gate, and
  `ArrivePhase` the phase of the arrival where a field needs it;
* `poll_fact` (`PollFact`): the same for a poll;
* `issue_fact` (`IssueFact`): the same for a tensor load and the mbarrier it completes on,
  with the region of the bytes it writes;
* `store_fact`: a tensor store is the store leader's, reads bytes of the union region, and is
  a store of the Store phase or of the epilogue;
* `acc_fact`: a thread's memory access of a byte of `state_acc` is made in the Conversion
  phase or in the Compute phase;
* `async_not_acc`: no asynchronous operation touches `state_acc`.

A field is then one of these with the mbarrier of its hypothesis (`Bar.loc_inj`: the
locations of the mbarriers of the blocks are distinct).

**What comes from where.** Startup: `Startup/Exports.lean`, `Contract.lean`, `Direct.lean`
(its exports have the alternative "the thread has left the phase", excluded by
`Startup.Inv.not_left`). Conversion: `event_at`, `stateAcc_phase`, `stateAcc_owner`. CarryLoad:
`event_at`, `touch_carry`, `ldAddr_frame`. Producer: `producer_good` with the position-level
shapes `arrive_shape`, `poll_shape`, `issue_shape`, `tileLoad_writeLoc`. Store: `store_good`
with `ev_*_inv`, `full_poll_store`, `empty_arrive_store`, `no_issue_store`, `store_store`,
`store_wait_store`. Epilogue: `kind_in`, `ts_in`, `ts_final`, `wr_final`, `no_read`. Compute:
`ComputeOwes`. Kinds of events that the kernel never fires: `Proof/Top/Safety.lean`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.FactsB
open PTX PTX.Proof PTX.PCC AsyncCopy MBarrier
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### What the Compute phase owes -/

/-- **The share of the Compute phase** (instructions 2106 to 2944: the tile loop of a compute
thread), in that phase's vocabulary: every field is about an event (or a memory access) of a
compute thread `g` at a followed state `s` with the phase's invariant
`Compute.Inv P L X g j0 k s`, where `j0` is the position of the phase's entry, a followed state
`s0` with the entry condition `Compute.In P L X g j0 s0`. -/
structure ComputeOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- The kinds of the events of the phase: a barrier, a poll, an arrival on an mbarrier, a
  proxy fence, a read, a write, a warp matrix event or undefined behaviour (so: no tensor load,
  no tensor store, no exit). -/
  kinds : ∀ {g j0 k : Nat} {s0 s : D} {e : Event}, g < L.threads → tid g < 128 →
    At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s → X.get (g, k) = some e →
      (∃ id cnt m, e.kind = .bar id cnt m) ∨ (∃ l q ok acq sc, e.kind = .wait l q ok acq sc) ∨
      (∃ l tx n rel sc, e.kind = .arrive l tx n rel sc) ∨
      (∃ px sc, e.kind = .fenceProxy px sc) ∨ (∃ a bs, e.kind = .rd a bs) ∨
      (∃ a bs, e.kind = .wr a bs) ∨ (∃ op own recv, e.kind = .matrix op own recv) ∨
      ∃ f, e.kind = .ub f
  /-- A poll of the phase acquires; it is a poll of the "full" mbarrier of a load stage of the
  thread's block, with the parity of the thread's earlier successful polls of it, or of the
  "empty" mbarrier of a store stage, with that parity plus one. -/
  poll : ∀ {g j0 k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope} {s0 s : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      acq = true ∧
      ((∃ st : Fin 3, m = (Bar.loadFull st).loc L (g / L.block) ∧
          p % 2 = okPolls m ((X.tr g).take k) % 2) ∨
        (∃ o : Fin 2, m = (Bar.storeEmpty o).loc L (g / L.block) ∧
          p % 2 = (okPolls m ((X.tr g).take k) + 1) % 2))
  /-- An arrival of the phase is one release arrival without transaction bytes, on the "empty"
  mbarrier of a load stage of the thread's block after more successful polls of the stage's
  "full" mbarrier than earlier arrivals, or on the "full" mbarrier of a store stage after more
  successful polls of the stage's "empty" mbarrier than earlier arrivals. -/
  arrive : ∀ {g j0 k pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope} {s0 s : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩ →
      tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      ((∃ st : Fin 3, m = (Bar.loadEmpty st).loc L (g / L.block) ∧
          arrivals m ((X.tr g).take k) + 1 ≤
            okPolls ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k)) ∨
        (∃ o : Fin 2, m = (Bar.storeFull o).loc L (g / L.block) ∧
          arrivals m ((X.tr g).take k) + 1 ≤
            okPolls ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k)))
  /-- Between an earlier memory access of the thread that covers a byte of the input buffer of
  load stage `st` and an arrival of the phase on the "empty" mbarrier of that stage, the thread
  executes a `fence.proxy.async.shared::cta` (the fence of the arrival's tile, at instruction
  2914: two events before the arrival). -/
  in_fence : ∀ {g j0 i e pce tx cnt : Nat} {a : Acc} {w : Bool} {l : Loc} {st : Fin 3}
    {rel : Bool} {sc : MbarScope} {s0 se : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g e se → Compute.Inv P L X g j0 e se →
    X.get (g, e) = some ⟨pce, .arrive ((Bar.loadEmpty st).loc L (g / L.block)) tx cnt rel sc⟩ →
    X.Access (g, i) a w → a.Covers l → InInput L (g / L.block) st.val l → i < e →
      ∃ f pcf, i < f ∧ f < e ∧
        X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩
  /-- Between an earlier memory access of the thread that covers a byte of the output buffer of
  store stage `o` and an arrival of the phase on the "full" mbarrier of that stage, the thread
  executes a `fence.proxy.async.shared::cta` (the event before the arrival). -/
  out_fence : ∀ {g j0 i e pce tx cnt : Nat} {a : Acc} {w : Bool} {l : Loc} {o : Fin 2}
    {rel : Bool} {sc : MbarScope} {s0 se : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g e se → Compute.Inv P L X g j0 e se →
    X.get (g, e) = some ⟨pce, .arrive ((Bar.storeFull o).loc L (g / L.block)) tx cnt rel sc⟩ →
    X.Access (g, i) a w → a.Covers l → InOutput L (g / L.block) o.val l → i < e →
      ∃ f pcf, i < f ∧ f < e ∧
        X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩
  /-- A memory access of the phase that covers a byte of the bfloat16 state copy `state_acc`
  of a block `c` is in the thread's own block, with six `bar.sync 0` before it. -/
  acc_phase : ∀ {g j0 k c : Nat} {a : Acc} {w : Bool} {l : Loc} {s0 s : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    X.Access (g, k) a w → a.Covers l → InStateAcc L c l →
      c = g / L.block ∧ bar0Before X (g, k) = 6
  /-- Two memory accesses of the phase (of compute threads `g` and `h`, each at a state of its
  own invariant) that cover one byte of `state_acc`, one of them a write, are one thread's:
  each compute thread reads and rewrites its own rows only. -/
  acc_owner : ∀ {g h j0 j0' k k' c : Nat} {a b : Acc} {w w' : Bool} {l : Loc} {s0 s s0' s' : D},
    g < L.threads → tid g < 128 → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    h < L.threads → tid h < 128 → At (code L) X h j0' s0' → Compute.In P L X h j0' s0' →
    At (code L) X h k' s' → Compute.Inv P L X h j0' k' s' →
    X.Access (g, k) a w → X.Access (h, k') b w' → (w = true ∨ w' = true) →
    a.Covers l → b.Covers l → InStateAcc L c l → g = h

/-! ### The followed state before an event, and small facts about threads and locations -/

/-- **A defined event fires from a followed state, which is in a phase**: the state, its
phase, and that no undefined-behaviour event of the thread precedes it. -/
theorem staged (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ s, At (code L) X g k s ∧ Stage P L X g k s ∧ NoUb X g k :=
  event_stage hpre hX he fun f h => hub e.pc f (by rw [← h])

/-- The state mbarrier of the block of thread `g`, as the startup phase writes its location. -/
theorem stateLoc_eq (hpre : Pre P L mem0) (g : Nat) :
    (⟨.shared, g / L.block, P.sharedBase + 98384⟩ : Loc) = Bar.state.loc L (g / L.block) := by
  simp only [Bar.loc, Bar.off, hpre.sharedBase]

/-- A thread with index below 128 in its block, in the protocol layer's terms. -/
theorem compute_mod (hpre : Pre P L mem0) (hr : tid g < 128) : g % L.block < 128 := by
  rw [block_mod hpre]
  exact hr

/-- `no_kind h`: closes a goal from `h`, a disjunction of "the event is of kind …" none of
which is the kind of the event at hand. -/
macro "no_kind " h:ident : tactic => `(tactic| (
  simp only [reduceCtorEq, exists_false, exists_const, or_self, false_and, and_false] at $h:ident))

/-! ### Arrivals on an mbarrier -/

/-- **What an arrival on mbarrier `b` of the thread's block is**: who arrives, the transaction
bytes, the count, that it releases, and the gate (the arrival follows more successful polls of
the partner mbarrier than the thread's earlier arrivals; on the state mbarrier it is the
thread's first). -/
@[expose, reducible]
def ArriveFact (L : Launch) (X : Execution) (g k tx cnt : Nat) (rel : Bool) :
    Bar → Prop
  | .state => g = loadLeader L (g / L.block) ∧ tx = 65536 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k) = 0
  | .loadFull s => g = loadLeader L (g / L.block) ∧ tx = 17984 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadFull s).loc L (g / L.block)) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.loadEmpty s).loc L (g / L.block)) ((X.tr g).take k)
  | .loadEmpty s => g % L.block < 128 ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadEmpty s).loc L (g / L.block)) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.loadFull s).loc L (g / L.block)) ((X.tr g).take k)
  | .storeFull o => g % L.block < 128 ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k)
  | .storeEmpty o => g = storeLeader L (g / L.block) ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k)

/-- **The state before event `k` of thread `g` is a state of the Compute phase**: a compute
thread, a followed state with the phase's invariant, and the followed entry state of the
phase. -/
@[expose]
def InCompute (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  tid g < 128 ∧ ∃ j0 s0 s, At (code L) X g j0 s0 ∧ Compute.In P L X g j0 s0 ∧
    At (code L) X g k s ∧ Compute.Inv P L X g j0 k s

/-- **The state before event `k` of thread `g` is a state of the Store phase**: a followed
state with the phase's invariant, and the followed entry state of the phase, at `j0 ≤ k`. -/
@[expose]
def InStore (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j0 s0 s, j0 ≤ k ∧ At (code L) X g j0 s0 ∧ Store.In P X g j0 s0 ∧
    At (code L) X g k s ∧ Store.Inv P X g k s

/-- **The phase of an arrival on mbarrier `b`**, where a field needs it: an arrival on the
"empty" mbarrier of a load stage or on the "full" mbarrier of a store stage is made in the
Compute phase, one on the "empty" mbarrier of a store stage in the Store phase. -/
@[expose, reducible]
def ArrivePhase (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Bar → Prop
  | .loadEmpty _ | .storeFull _ => InCompute P L X g k
  | .storeEmpty _ => InStore P L X g k
  | _ => True

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hC : ComputeOwes P L X)
include hpre hX hC

/-- **Every arrival on an mbarrier** is on one of the eleven mbarriers of the thread's own
block, with that mbarrier's facts, in that mbarrier's phase. -/
theorem arrive_fact {k pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧ ArriveFact L X g k tx cnt rel b ∧
      ArrivePhase P L X g k b := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hS, hub⟩ := staged hpre hX he (fun _ _ h => by cases h)
  cases hS with
  | startup hI =>
    rcases Startup.arrive_startup hpre hX hg he hσ with ⟨-, rfl, rfl, rfl, rfl, -, h128, hl⟩ | h
    · exact ⟨.state, stateLoc_eq hpre g, ⟨Producer.leader_eq hpre h128, rfl, rfl, rfl,
        Startup.arrivals_zero (congrArg Startup.Led.arrs hl)⟩, trivial⟩
    · exact absurd h hI.inv.not_left
  | conversion past hj hI =>
    obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    have hk := hev.phaseKind
    simp only [Conversion.PhaseKind] at hk
    no_kind hk
  | carryLoad past hj hI =>
    obtain ⟨pos, -, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    have hk := hev.kind_cases
    no_kind hk
  | compute hr past hj hin hI =>
    obtain ⟨rfl, rfl, rfl, h⟩ := hC.arrive hg hr past.state hin hσ hI he
    rcases h with ⟨st, rfl, hgate⟩ | ⟨o, rfl, hgate⟩
    · exact ⟨.loadEmpty st, rfl, ⟨compute_mod hpre hr, rfl, rfl, rfl, hgate⟩,
        hr, _, _, s, past.state, hin, hσ, hI⟩
    · exact ⟨.storeFull o, rfl, ⟨compute_mod hpre hr, rfl, rfl, rfl, hgate⟩,
        hr, _, _, s, past.state, hin, hσ, hI⟩
  | producer hr past hj hen hI =>
    obtain ⟨pos, w, p, x, rfl, hR, hl, hev, -⟩ := Producer.producer_good hpre hX hg hr he hσ hI
    obtain ⟨tt, -, -, rfl, rfl, rfl, rfl, -, h128, ha, hp, -⟩ := Producer.arrive_shape hR hl hev
    refine ⟨.loadFull (Producer.stage tt), rfl,
      ⟨Producer.leader_eq hpre h128, rfl, rfl, rfl, ?_⟩, trivial⟩
    show arrivals (Producer.fullLoc L (g / L.block) (Producer.stage tt)) _ + 1 ≤
      okPolls (Producer.emptyLoc L (g / L.block) (Producer.stage tt)) _
    omega
  | store hr past hj hin hI hW =>
    obtain ⟨t, -, -, -, rfl, hlead, rfl, rfl, rfl, -, -, hgate, -⟩ :=
      Store.empty_arrive_store hpre hX hg he hσ (hI hub)
    exact ⟨.storeEmpty (stageOf t), rfl, ⟨hlead, rfl, rfl, rfl, hgate⟩,
      _, _, s, hj, past.state, hin, hσ, hI hub⟩
  | epilogue past hj hW hI =>
    have hk := Epilogue.kind_in hpre hX hg ⟨_, past.state, past.into⟩ hj he
    no_kind hk

end

/-! ### Polls of an mbarrier -/

/-- **What a poll of mbarrier `b` of the thread's block is**: who polls, the parity (that of
the thread's earlier successful polls of the mbarrier, plus one on an "empty" mbarrier of the
load pipeline or of the store pipeline; 0 on the state mbarrier), and that a successful poll
acquires (on the state mbarrier also that it is the thread's first). -/
@[expose, reducible]
def PollFact (L : Launch) (X : Execution) (g k p : Nat) (ok acq : Bool) :
    Bar → Prop
  | .state => p % 2 = 0 ∧
      (ok = true → acq = true ∧
        okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) = 0)
  | .loadFull s => g % L.block < 128 ∧
      p % 2 = okPolls ((Bar.loadFull s).loc L (g / L.block)) ((X.tr g).take k) % 2 ∧
      (ok = true → acq = true)
  | .loadEmpty s => g = loadLeader L (g / L.block) ∧
      p % 2 = (okPolls ((Bar.loadEmpty s).loc L (g / L.block)) ((X.tr g).take k) + 1) % 2 ∧
      (ok = true → acq = true)
  | .storeFull o => g = storeLeader L (g / L.block) ∧
      p % 2 = okPolls ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) % 2 ∧
      (ok = true → acq = true)
  | .storeEmpty o => g % L.block < 128 ∧
      p % 2 = (okPolls ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) + 1) % 2 ∧
      (ok = true → acq = true)

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hC : ComputeOwes P L X)
include hpre hX hC

/-- **Every poll of an mbarrier** is of one of the eleven mbarriers of the thread's own block,
with that mbarrier's facts. -/
theorem poll_fact {k pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m q ok acq sc⟩) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧ PollFact L X g k q ok acq b := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hS, hub⟩ := staged hpre hX he (fun _ _ h => by cases h)
  cases hS with
  | startup hI =>
    rcases Startup.wait_startup hpre hX hg he hσ with ⟨-, rfl, rfl, rfl, -, -, hp⟩ | h
    · exact ⟨.state, stateLoc_eq hpre g, rfl, fun _ => ⟨rfl, Startup.okPolls_zero hp⟩⟩
    · exact absurd h hI.inv.not_left
  | conversion past hj hI =>
    obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    have hk := hev.phaseKind
    simp only [Conversion.PhaseKind] at hk
    no_kind hk
  | carryLoad past hj hI =>
    obtain ⟨pos, -, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    have hk := hev.kind_cases
    no_kind hk
  | compute hr past hj hin hI =>
    obtain ⟨rfl, h⟩ := hC.poll hg hr past.state hin hσ hI he
    rcases h with ⟨st, rfl, hpar⟩ | ⟨o, rfl, hpar⟩
    · exact ⟨.loadFull st, rfl, compute_mod hpre hr, hpar, fun _ => rfl⟩
    · exact ⟨.storeEmpty o, rfl, compute_mod hpre hr, hpar, fun _ => rfl⟩
  | producer hr past hj hen hI =>
    obtain ⟨pos, w, p, x, rfl, hR, hl, hev, -⟩ := Producer.producer_good hpre hX hg hr he hσ hI
    obtain ⟨tt, rfl, rfl, rfl, -, h128, hpolls, -, -⟩ := Producer.poll_shape hR hl hev
    refine ⟨.loadEmpty (Producer.stage tt), rfl, Producer.leader_eq hpre h128, ?_,
      fun _ => rfl⟩
    show Producer.par tt % 2 =
      (okPolls (Producer.emptyLoc L (g / L.block) (Producer.stage tt)) _ + 1) % 2
    rw [hpolls]
    simp only [Producer.par]
    omega
  | store hr past hj hin hI hW =>
    obtain ⟨t, -, -, -, rfl, hlead, rfl, -, -, -, hpar, -⟩ :=
      Store.full_poll_store hpre hX hg he hσ (hI hub)
    exact ⟨.storeFull (stageOf t), rfl, hlead, hpar, fun _ => rfl⟩
  | epilogue past hj hW hI =>
    have hk := Epilogue.kind_in hpre hX hg ⟨_, past.state, past.into⟩ hj he
    no_kind hk

end

/-! ### Tensor loads -/

/-- **What a tensor load that completes on mbarrier `b` of the thread's block is**: on the
state mbarrier the load leader's load of 4096 bytes with fewer than 16 predecessors; on the
"full" mbarrier of a load stage the load leader's load at the position, among the 70 loads of
a tile, of its number of predecessors on the mbarrier, after the poll of the stage's "empty"
mbarrier and the arrival on its "full" mbarrier of that use. No load completes on another
mbarrier. -/
@[expose, reducible]
def IssueFact (L : Launch) (X : Execution) (g k : Nat) (sp : TensorCopy.Spec) :
    Bar → Prop
  | .state => g = loadLeader L (g / L.block) ∧ TensorTransfer.bytes sp.descriptor = 4096 ∧
      ((X.tr g).take k).countP (issuesTo (Bar.state.loc L (g / L.block))) < 16
  | .loadFull s => g = loadLeader L (g / L.block) ∧
      TensorTransfer.bytes sp.descriptor =
        loadBytes (((X.tr g).take k).countP
          (issuesTo ((Bar.loadFull s).loc L (g / L.block))) % 70) ∧
      ((X.tr g).take k).countP (issuesTo ((Bar.loadFull s).loc L (g / L.block))) / 70 + 1 ≤
        okPolls ((Bar.loadEmpty s).loc L (g / L.block)) ((X.tr g).take k) ∧
      ((X.tr g).take k).countP (issuesTo ((Bar.loadFull s).loc L (g / L.block))) / 70 + 1 ≤
        arrivals ((Bar.loadFull s).loc L (g / L.block)) ((X.tr g).take k)
  | _ => False

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hC : ComputeOwes P L X)
include hpre hX hC

/-- **Every tensor load** completes on the state mbarrier or on the "full" mbarrier of a load
stage of the thread's own block, with that mbarrier's facts, and every byte it writes is a
byte of the union region of that block. -/
theorem issue_fact {k pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩) :
    ∃ b : Bar, sp.mbar = b.loc L (g / L.block) ∧ IssueFact L X g k sp b ∧
      ∀ x y z l, TensorCopy.writeLoc sp x y z = some l → InUnion L (g / L.block) l := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hS, hub⟩ := staged hpre hX he (fun _ _ h => by cases h)
  cases hS with
  | startup hI =>
    rcases Startup.issue_startup hpre hX hg he hσ with ⟨j, -, -, rfl, -, -⟩ | h
    · have hm : (Startup.stateSpec P L g j.val).mbar = Bar.state.loc L (g / L.block) :=
        stateLoc_eq hpre g
      rcases Startup.state_issue_startup hpre hX hg he hm hσ with hfact | h
      · refine ⟨.state, hm, hfact, fun x y z l hw => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := writeLoc_range (P := P) hw
        have h8 : mapBytes 8 = 4096 := rfl
        have hj := j.isLt
        have hb := hpre.sharedBase
        exact ⟨h1, h2, by omega, by omega⟩
      · exact absurd h hI.inv.not_left
    · exact absurd h hI.inv.not_left
  | conversion past hj hI =>
    obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    have hk := hev.phaseKind
    simp only [Conversion.PhaseKind] at hk
    no_kind hk
  | carryLoad past hj hI =>
    obtain ⟨pos, -, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    have hk := hev.kind_cases
    no_kind hk
  | compute hr past hj hin hI =>
    have hk := hC.kinds hg hr past.state hin hσ hI he
    no_kind hk
  | producer hr past hj hen hI =>
    obtain ⟨pos, w, p, x, rfl, hR, hl, hev, -⟩ := Producer.producer_good hpre hX hg hr he hσ hI
    obtain ⟨tt, i, -, hi, -, -, rfl, h128, hc, hp, ha, -⟩ := Producer.issue_shape hR hl hev
    have hc' : ((X.tr g).take k).countP
        (issuesTo ((Bar.loadFull (Producer.stage tt)).loc L (g / L.block))) =
          70 * (tt / 3) + i := hc
    have hm : (Producer.tileLoad P L g tt i).mbar =
        (Bar.loadFull (Producer.stage tt)).loc L (g / L.block) := by
      rw [Producer.tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre]
    have hbytes : TensorTransfer.bytes (Producer.tileLoad P L g tt i).descriptor =
        loadBytes i := by
      rw [Producer.tileLoad, loadSpec_bytes]
      exact Producer.mapBytes_eq i hi
    have hmod : (70 * (tt / 3) + i) % 70 = i := by omega
    refine ⟨.loadFull (Producer.stage tt), hm,
      ⟨Producer.leader_eq hpre h128, ?_, ?_, ?_⟩, fun x y z l hw => ?_⟩
    · rw [hc', hmod, hbytes]
    · rw [hc']
      show _ ≤ okPolls (Producer.emptyLoc L (g / L.block) (Producer.stage tt)) _
      omega
    · rw [hc']
      show _ ≤ arrivals (Producer.fullLoc L (g / L.block) (Producer.stage tt)) _
      omega
    · exact InInput.union (Producer.stage tt).isLt (Producer.tileLoad_writeLoc hpre hi hw).1
  | store hr past hj hin hI hW =>
    exact (Store.no_issue_store hpre hX hg he hσ (hI hub)).elim
  | epilogue past hj hW hI =>
    have hk := Epilogue.kind_in hpre hX hg ⟨_, past.state, past.into⟩ hj he
    no_kind hk

/-! ### Tensor stores -/

omit hC in
/-- The kinds of the events of the startup phase, at a state of its invariant. -/
theorem startup_kind {k : Nat} {s : D} {e : Event} (hI : Startup.InvE P X g k s)
    (he : X.get (g, k) = some e) (hσ : At (code L) X g k s) :
    Startup.phaseKind e.kind = true := by
  rcases Startup.event_at hpre hX (Frame.lt_of_get hX he) he hσ with ⟨pos, -, -, hev⟩ | h
  · exact hev.phaseKind
  · exact absurd h hI.inv.not_left

/-- **Every tensor store** is the store leader's; every byte it reads is a byte of the union
region of its block; and it is a store of the Store phase, or (a store of the final state, in
the epilogue) eight `bar.sync 0` precede it. -/
theorem store_fact {k pc al : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) :
    g = storeLeader L (g / L.block) ∧
      (∀ x y z l, TensorStore.readLoc sp x y z = some l → InUnion L (g / L.block) l) ∧
      (InStore P L X g k ∨ bar0Before X (g, k) = 8) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hS, hub⟩ := staged hpre hX he (fun _ _ h => by cases h)
  cases hS with
  | startup hI =>
    have hk := startup_kind hpre hX hI he hσ
    simp [Startup.phaseKind] at hk
  | conversion past hj hI =>
    obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    have hk := hev.phaseKind
    simp only [Conversion.PhaseKind] at hk
    no_kind hk
  | carryLoad past hj hI =>
    obtain ⟨pos, -, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    have hk := hev.kind_cases
    no_kind hk
  | compute hr past hj hin hI =>
    have hk := hC.kinds hg hr past.state hin hσ hI he
    no_kind hk
  | producer hr past hj hen hI =>
    obtain ⟨pos, w, p, x, rfl, hR, hl, hev, -⟩ := Producer.producer_good hpre hX hg hr he hσ hI
    have hk := Producer.ev_kinds hev
    no_kind hk
  | store hr past hj hin hI hW =>
    obtain ⟨pos, hR, hl, hev, -⟩ := Store.store_good hpre hX hg he hσ (hI hub)
    obtain ⟨t, i, rfl, -, rfl⟩ := Store.ev_ts_inv hev
    exact ⟨Store.leader_at hpre hR (by intro h; cases h),
      fun x y z l hrl => (Store.store_store hpre hX hg he hrl hσ (hI hub)).1,
      .inl ⟨_, _, s, hj, past.state, hin, hσ, hI hub⟩⟩
  | epilogue past hj hW hI =>
    have hE : Epilogue.Entered P L X g _ := ⟨_, past.state, past.into⟩
    obtain ⟨i, h160, -, -, -, -, hb⟩ := Epilogue.ts_in hpre hX hg hE hj he
    exact ⟨Epilogue.storeLeader_of hpre h160,
      fun x y z l hrl => (Epilogue.ts_final hpre hX hg hE hj he hrl).2.2, .inr hb⟩

/-! ### Memory accesses and the bfloat16 state copy -/

omit hpre hX hC in
/-- A byte of the union region is no byte of `state_acc`. -/
theorem union_not_acc {c c' : Nat} {l : Loc} (h : InUnion L c l) (h' : InStateAcc L c' l) :
    False := by
  have h1 := h.2.2.1
  have h2 := h'.2.2.2
  omega

/-- **Every memory access of a thread that covers a byte of `state_acc`** of a block is an
access of a thread of that block at a followed state of the Conversion phase, with three
`bar.sync 0` before it, or of the Compute phase, with six. -/
theorem acc_fact {k c : Nat} {a : Acc} {w : Bool} {l : Loc} (hacc : X.Access (g, k) a w)
    (hcov : a.Covers l) (hl : InStateAcc L c l) :
    g < L.threads ∧ c = g / L.block ∧ ∃ s, At (code L) X g k s ∧
      ((bar0Before X (g, k) = 3 ∧ ∃ j0, Conversion.Inv P X g j0 k s) ∨
        (bar0Before X (g, k) = 6 ∧ tid g < 128 ∧ ∃ j0 s0, At (code L) X g j0 s0 ∧
          Compute.In P L X g j0 s0 ∧ Compute.Inv P L X g j0 k s)) := by
  obtain ⟨e, he, hao, hrw⟩ : ∃ e, X.get (g, k) = some e ∧ Protocol.AccessOf e a ∧
      ((∃ pc bs, e = ⟨pc, .rd a bs⟩) ∨ ∃ pc bs, e = ⟨pc, .wr a bs⟩) := by
    rcases hacc with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
    · exact ⟨_, he, rfl, .inl ⟨pc, bs, rfl⟩⟩
    · exact ⟨_, he, rfl, .inr ⟨pc, bs, rfl⟩⟩
    · exact absurd he (no_rmw hX)
  have hg := Frame.lt_of_get hX he
  have hb := hpre.sharedBase
  obtain ⟨s, hσ, hS, hub⟩ := staged hpre hX he (by
    rintro pc f rfl
    rcases hrw with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  refine ⟨hg, ?_⟩
  cases hS with
  | startup hI =>
    exfalso
    rcases Startup.touch_startup hpre hX hg he hσ (.inl hao) with
      (⟨i, -, rfl⟩ | ⟨j, -, x, y, z, h | h⟩) | h
    · have h1 : l.space = .global := hcov.1
      rw [hl.1] at h1
      cases h1
    · have h1 : l.space = a.loc.space := hcov.1
      rw [hl.1, Execution.tensor_readLoc_global h] at h1
      cases h1
    · obtain ⟨-, -, h3, -⟩ := writeLoc_range (P := P) h
      have h4 := hcov.2.2.1
      have h5 := hl.2.2.2
      omega
    · exact hI.inv.not_left h
  | conversion past hj hI =>
    obtain ⟨-, h2, h3, -⟩ := Conversion.stateAcc_phase hpre hX hg hσ hI hacc hcov hl
    exact ⟨h2, s, hσ, .inl ⟨h3, _, hI⟩⟩
  | carryLoad past hj hI =>
    exfalso
    obtain ⟨j, rfl, hc⟩ := CarryLoad.touch_carry hpre hX hg he hσ hI (.inl hao)
    obtain ⟨f1, -⟩ := CarryLoad.ldAddr_frame hpre hc j.isLt
    have h4 : CarryLoad.ldAddr P g j.val ≤ l.addr := hcov.2.2.1
    have h5 := hl.2.2.2
    omega
  | compute hr past hj hin hI =>
    obtain ⟨h1, h2⟩ := hC.acc_phase hg hr past.state hin hσ hI hacc hcov hl
    exact ⟨h1, s, hσ, .inr ⟨h2, hr, _, _, past.state, hin, hI⟩⟩
  | producer hr past hj hen hI =>
    exfalso
    obtain ⟨pos, w', p, x, rfl, hR, hl', hev, -⟩ :=
      Producer.producer_good hpre hX hg hr he hσ hI
    have hk := Producer.ev_kinds hev
    rcases hrw with ⟨pc, bs, rfl⟩ | ⟨pc, bs, rfl⟩ <;> no_kind hk
  | store hr past hj hin hI hW =>
    exfalso
    obtain ⟨pos, hR, hl', hev, -⟩ := Store.store_good hpre hX hg he hσ (hI hub)
    rcases hrw with ⟨pc, bs, rfl⟩ | ⟨pc, bs, rfl⟩
    · obtain ⟨t, row, cc, m, -, -, -, rfl, -⟩ := Store.ev_rd_inv hev
      have h4 : P.sharedBase + 4096 * (t % 2) + 16 * row + 86912 + 256 * cc + 4 * m ≤ l.addr :=
        hcov.2.2.1
      have h5 := hl.2.2.2
      omega
    · obtain ⟨t, row, cc, j, -, -, rfl, -⟩ := Store.ev_wr_inv hev
      have h1 : l.space = .global := hcov.1
      rw [hl.1] at h1
      cases h1
  | epilogue past hj hW hI =>
    exfalso
    have hE : Epilogue.Entered P L X g _ := ⟨_, past.state, past.into⟩
    rcases hrw with ⟨pc, bs, rfl⟩ | ⟨pc, bs, rfl⟩
    · exact (Epilogue.no_read hpre hX hg hE hj he).1 a bs rfl
    · exact union_not_acc (Epilogue.wr_final hpre hX hg hE hj he hcov).2.2.1 hl

/-- **No asynchronous operation touches `state_acc`**: a footprint of the operation an event
issues (the bytes a tensor load writes, the bytes a tensor store reads; the kernel issues no
other asynchronous operation into shared memory) covers no byte of `state_acc`. -/
theorem async_not_acc {k c : Nat} {e : Event} {a : Acc} {l : Loc} (he : X.get (g, k) = some e)
    (ha : Protocol.AsyncOf e a) (hcov : a.Covers l) (hl : InStateAcc L c l) : False := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | tc t => exact Proof.Top.noTc hX (g, k) pc t he
  | tensorStore al sp =>
    obtain ⟨-, x, y, z, h | h⟩ := ha
    · have h1 := ((store_fact hpre hX hC he).2.1 x y z a.loc h).2.2.1
      have h2 := hcov.2.2.1
      have h3 := hl.2.2.2
      omega
    · have h1 : l.space = a.loc.space := hcov.1
      rw [hl.1, Execution.store_writeLoc_global h] at h1
      cases h1
  | tensorIssue al sp =>
    obtain ⟨-, x, y, z, h | h⟩ := ha
    · have h1 : l.space = a.loc.space := hcov.1
      rw [hl.1, Execution.tensor_readLoc_global h] at h1
      cases h1
    · obtain ⟨b, -, -, hw⟩ := issue_fact hpre hX hC he
      have h1 := (hw x y z a.loc h).2.2.1
      have h2 := hcov.2.2.1
      have h3 := hl.2.2.2
      omega
  | tensorPrefetch al sp => exact Proof.Top.noTensorPrefetch hX ⟨pc, he⟩
  | clcIssue sp tg => exact Proof.Top.noClcIssue hX ⟨pc, he⟩
  | copy sp => exact Proof.Top.noCopy hX (g, k) sp ⟨pc, he⟩
  | bulkPrefetch src => exact (noEvents hX).prefetch (g, k) src ⟨pc, he⟩
  | _ => exact ha.elim

end

/-! ### The four contracts, from `ComputeOwes` -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hC : ComputeOwes P L X)
include hpre hX hC

/-- **The thread facts of the state mbarrier** (`Protocol/StateBar.lean`). -/
theorem stateFacts_of : StateFacts L X where
  arrive := by
    intro g i pc tx cnt c rel sc _ he
    obtain ⟨b, hb, hf, -⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact hf
  issue := by
    intro g i pc al c sp _ he hm
    obtain ⟨b, hb, hf, -⟩ := issue_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj (hm.symm.trans hb)
    exact hf
  poll := by
    intro g i pc p c ok acq sc _ he
    obtain ⟨b, hb, hf⟩ := poll_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact ⟨rfl, hf⟩

/-- **The thread facts of the load pipeline** (`Protocol/LoadRing.lean`). -/
theorem loadFacts_of : LoadFacts L X where
  full_arrive := by
    intro g i pc tx cnt c s rel sc _ he
    obtain ⟨b, hb, hf, -⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact hf
  full_issue := by
    intro g i pc al c s sp _ he hm
    obtain ⟨b, hb, hf, -⟩ := issue_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj (hm.symm.trans hb)
    exact hf
  full_poll := by
    intro g i pc p c s ok acq sc _ he
    obtain ⟨b, hb, hf⟩ := poll_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact ⟨hf.1, rfl, hf.2⟩
  empty_arrive := by
    intro g i pc tx cnt c s rel sc _ he
    obtain ⟨b, hb, hf, -⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact ⟨hf.1, rfl, hf.2⟩
  empty_poll := by
    intro g i pc p c s ok acq sc _ he
    obtain ⟨b, hb, hf⟩ := poll_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact hf
  no_tensor_empty := by
    intro i pc a c s sp he hm
    obtain ⟨g, k⟩ := i
    obtain ⟨b, hb, hf, -⟩ := issue_fact hpre hX hC he
    obtain ⟨rfl, -⟩ := Bar.loc_inj (hm.symm.trans hb)
    exact hf
  in_fence := by
    intro g i e pce tx cnt a w l s rel sc hg hacc hcov hl hie he
    obtain ⟨b, hb, -, hph⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, -⟩ := Bar.loc_inj hb
    obtain ⟨hr, j0, s0, se, h0, hin, hσ, hI⟩ := hph
    exact hC.in_fence hg hr h0 hin hσ hI he hacc hcov hl hie

/-- **The thread facts of the store pipeline** (`Protocol/StoreRing.lean`). -/
theorem storeFacts_of : StoreFacts L X where
  full_arrive := by
    intro g i pc tx cnt c o rel sc _ he
    obtain ⟨b, hb, hf, -⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact ⟨hf.1, rfl, hf.2⟩
  full_poll := by
    intro g i pc p c o ok acq sc _ he
    obtain ⟨b, hb, hf⟩ := poll_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact hf
  empty_arrive := by
    intro g i pc tx cnt c o rel sc _ he
    obtain ⟨b, hb, hf, -⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact hf
  empty_poll := by
    intro g i pc p c o ok acq sc _ he
    obtain ⟨b, hb, hf⟩ := poll_fact hpre hX hC he
    obtain ⟨rfl, rfl⟩ := Bar.loc_inj hb
    exact ⟨hf.1, rfl, hf.2⟩
  no_tensor := by
    intro i pc a c o sp he
    obtain ⟨g, k⟩ := i
    obtain ⟨b, hb, hf, -⟩ := issue_fact hpre hX hC he
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨rfl, -⟩ := Bar.loc_inj (hm.symm.trans hb)
      exact hf
    · obtain ⟨rfl, -⟩ := Bar.loc_inj (hm.symm.trans hb)
      exact hf
  out_fence := by
    intro g i e pce tx cnt a w l o rel sc hg hacc hcov hl hie he
    obtain ⟨b, hb, -, hph⟩ := arrive_fact hpre hX hC he
    obtain ⟨rfl, -⟩ := Bar.loc_inj hb
    obtain ⟨hr, j0, s0, se, h0, hin, hσ, hI⟩ := hph
    exact hC.out_fence hg hr h0 hin hσ hI he hacc hcov hl hie
  store_wait := by
    intro c i e pc addr pce tx cnt x y z sp l o rel sc he _ _ hie hee
    have hg := Frame.lt_of_get hX he
    obtain ⟨b, hb, -, hph⟩ := arrive_fact hpre hX hC hee
    obtain ⟨rfl, -⟩ := Bar.loc_inj hb
    obtain ⟨j0e, s0e, se, -, -, -, hσe, hIe⟩ := hph
    rcases (store_fact hpre hX hC he).2.2 with ⟨j0, s0, s, hj, h0, hin, hσ, hI⟩ | h8
    · exact Store.store_wait_store hpre hX hg ⟨s0, h0, hin⟩ hj he hσ hI hie hee hσe hIe
    · exfalso
      obtain ⟨t, -, -, -, -, -, -, -, -, -, -, -, h6⟩ :=
        Store.empty_arrive_store hpre hX hg hee hσe hIe
      have hmono : bar0Before X (storeLeader L c, i) ≤ bar0Before X (storeLeader L c, e) :=
        (List.take_sublist_take_left (Nat.le_of_lt hie)).countP_le
      omega

/-- **The thread facts of the bfloat16 state copy `state_acc`** (`Protocol/Regions.lean`). -/
theorem stateAccFacts_of : StateAccFacts L X where
  thread_only := by
    intro ref a w l c hi hcov hl
    rcases ref with i | ⟨⟨g, k⟩, p⟩
    · exact ⟨i, rfl⟩
    · exfalso
      obtain ⟨e, he, ha⟩ := Protocol.asyncFootprint_asyncOf hi.2
      exact async_not_acc hpre hX hC he ha hcov hl
  phase := by
    intro g i a w l c hacc hcov hl
    obtain ⟨hg, hc, s, -, h | h⟩ := acc_fact hpre hX hC hacc hcov hl
    · exact ⟨hg, hc, .inl h.1⟩
    · exact ⟨hg, hc, .inr h.1⟩
  owner := by
    intro g i h j a b w w' l c ha hb hw hca hcb hl heq
    obtain ⟨hg, -, s, hσ, h1 | h1⟩ := acc_fact hpre hX hC ha hca hl <;>
      obtain ⟨hh, -, s', hσ', h2 | h2⟩ := acc_fact hpre hX hC hb hcb hl
    · obtain ⟨-, j0, hI⟩ := h1
      obtain ⟨-, j0', hI'⟩ := h2
      exact Conversion.stateAcc_owner hpre hX hg hh hσ hI hσ' hI' ha hb hca hcb hl
    · have := h1.1
      have := h2.1
      omega
    · have := h1.1
      have := h2.1
      omega
    · obtain ⟨-, hr, j0, s0, h0, hin, hI⟩ := h1
      obtain ⟨-, hr', j0', s0', h0', hin', hI'⟩ := h2
      exact hC.acc_owner hg hr h0 hin hσ hI hh hr' h0' hin' hσ' hI' ha hb hw hca hcb hl

/-- **The contract of the exports layer** (`Protocol/Export.lean: Facts`), from the three
structures of the other half of the fields (barrier events, mbarrier initialization, exits:
`Ref/Assembly/FactsA.lean`). -/
theorem facts_of (hB : BarFacts L X (ctaTiles P)) (hI : InitFacts L X)
    (hLife : LifeFacts L X (ctaTiles P)) : Facts P L X :=
  ⟨hB, hI, loadFacts_of hpre hX hC, storeFacts_of hpre hX hC, stateFacts_of hpre hX hC,
    stateAccFacts_of hpre hX hC, hLife⟩

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.FactsB

end
end

section

public section

/-!
# The memory operations of an execution, in three classes

`DirectMem.lean` classifies the events of a thread (`MemEv`). This file classifies the memory
operations of an execution: the intents `X.Intent r a w` ("the operation `r`, a thread event or
a stage of an asynchronous operation, has the footprint `a`, and writes when `w`"), pending or
performed. `intent_class` puts every intent into one of three classes:

1. the footprint lies in the *window* of the issuing thread (`InWin`: the first 98304 bytes of
   the shared memory of its own block);
2. the operation is a read of *launch input bytes* of global memory (`Input`);
3. the operation is a *global write* (`GWrite`): an element store of a partial last tile (a
   thread write at a state of the Store phase), the write of one byte of a tensor store of a
   full tile (Store phase), or the write of one byte of a tensor store of the final state
   (epilogue).

`no_nc` adds that no event of the kernel is an `nc` read, so the intents are all the memory
operations (`Execution.MemTouches`).

For a global write, `GWrite.frame` says that every byte it covers is a byte of the output of a
token of the batch or a byte of the final state, and `GWrite.unique` that two global writes
that cover one byte are one operation. The identification behind the second:

* a covered byte of the output array determines the sequence and the head, hence the thread
  block and its store leader (`outTag_inj`), the token (hence the tile and the row), the
  feature and the byte;
* a tile is stored either by tensor stores (a full tile) or by element stores (the partial
  last tile), never both;
* the position of the Store phase determines the count of the thread's earlier tensor stores
  (earlier global writes), so two events at one position are one event (`same_count`);
* a byte of the final state determines the thread block, the store (eight key features each)
  and the slot (`Epilogue.ts_state`), and the trace index of store `i` is the epilogue's entry
  index plus `3 + i`; a thread enters the epilogue once (`entered_unique`);
* the output array and the final state do not overlap (`Pre.outputApartFinal`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (storeLeader blockOf)

noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Small facts -/

/-- A byte covered by a footprint is in the footprint's memory space. -/
theorem covers_space {a : Acc} {l : Loc} (h : a.Covers l) : l.space = a.loc.space := h.1

/-- Two events of one class at positions with the same count of earlier events of the class
are one event. -/
theorem same_count {c : Event → Bool} {k k' : Nat} {e e' : Event} (he : X.get (g, k) = some e)
    (he' : X.get (g, k') = some e') (hc : c e = true) (hc' : c e' = true)
    (h : ((X.tr g).take k).countP c = ((X.tr g).take k').countP c) : k = k' :=
  Nat.le_antisymm (Store.lt_of_count rfl he' hc' h.symm) (Store.lt_of_count rfl he hc h)

/-- The output array and the final state do not overlap. -/
theorem not_output_state (hpre : Pre P L mem0) {l : Loc} (ho : P.OutputByte l)
    (hs : P.StateByte l) : False := by
  obtain ⟨k, hk, rfl⟩ := Top.outputByte_range ho
  obtain ⟨k', hk', he⟩ := Top.stateByte_range hs
  have hap := hpre.outputApartFinal
  simp only [Loc.mk.injEq, true_and] at he
  unfold Apart at hap
  omega

/-! ### The Store phase: a tensor store, an element store -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **A tensor store at a state of the Store phase** is store `i` of a full tile `t` by the
store leader of the block, with `16 t + i` earlier tensor stores of the thread. -/
theorem tile_at {k pc al : Nat} {sp : TensorStore.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) :
    ∃ t, ∃ i : Fin 16, sp = Store.tileSpec P g t i.val ∧
      16 * t + 16 ≤ P.length (seqOf P g) ∧ g = storeLeader L (g / L.block) ∧
      ((X.tr g).take k).countP Store.isTStore = 16 * t + i.val := by
  obtain ⟨pos, hr, hl, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
  obtain ⟨t, i, rfl, -, rfl⟩ := Store.ev_ts_inv hev
  exact ⟨t, i, rfl, hr.pos.2.1, Store.leader_at hpre hr (by intro h; cases h),
    congrArg Store.Led.tstores hl⟩

/-- **A write event at a state of the Store phase** is element store `j` of chunk `c` of row
`row` of the partial last tile `t`, by the store leader of the block, with
`8 (16 row + c) + j` earlier global writes of the thread. -/
theorem elem_at {k pc : Nat} {a : Acc} {bs : List Byte} {s : D}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) :
    ∃ t row c, ∃ j : Fin 8, a = Store.wrAcc P g t row c j.val ∧
      P.length (seqOf P g) < 16 * t + 16 ∧ row < P.length (seqOf P g) - 16 * t ∧ c < 16 ∧
      g = storeLeader L (g / L.block) ∧
      ((X.tr g).take k).countP Store.isGWrite = 8 * (16 * row + c) + j.val := by
  obtain ⟨pos, hr, hl, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
  obtain ⟨t, row, c, j, rfl, -, rfl, -⟩ := Store.ev_wr_inv hev
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  exact ⟨t, row, c, j, rfl, hpart, hrow, hc, Store.leader_at hpre hr (by intro h; cases h),
    congrArg Store.Led.gstores hl⟩

/-- A byte that a tensor store of the Store phase reads is in the thread's window. -/
theorem tile_read_win {k pc al x y z : Nat} {sp : TensorStore.Spec} {s : D} {l : Loc}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) (hl : TensorStore.readLoc sp x y z = some l) :
    InWin P L g l 1 := by
  obtain ⟨t, i, rfl, -, -, -⟩ := tile_at hpre hX hg he hσ hI
  obtain ⟨h1, h2, h3, h4⟩ := readLoc_range hl
  have h256 : mapBytes 10 = 256 := rfl
  rw [h256] at h4
  have h2' : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hi := i.isLt
  exact ⟨h1, by rw [h2, block_div hpre], by omega, by omega⟩

/-- A byte that a tensor store of the epilogue reads is in the thread's window. -/
theorem final_read_win {k pc al x y z j0 : Nat} {sp : TensorStore.Spec} {l : Loc}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hE : Epilogue.Entered P L X g j0)
    (hj : j0 ≤ k) (hl : TensorStore.readLoc sp x y z = some l) : InWin P L g l 1 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := Epilogue.ts_final hpre hX hg hE hj he hl
  have hb := hpre.sharedBase
  exact ⟨h1, h2, by omega, by omega⟩

/-- A tensor store of the Store phase is no reduction. -/
theorem tile_reduce {k pc al : Nat} {sp : TensorStore.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) : sp.reduce = none := by
  obtain ⟨t, i, rfl, -⟩ := tile_at hpre hX hg he hσ hI
  rfl

/-- A tensor store of the epilogue is no reduction. -/
theorem final_reduce {k pc al j0 : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hE : Epilogue.Entered P L X g j0)
    (hj : j0 ≤ k) : sp.reduce = none := by
  obtain ⟨i, -, -, -, -, rfl, -⟩ := Epilogue.ts_in hpre hX hg hE hj he
  rfl

/-- **A thread enters the epilogue once**: two entry positions before one event are equal. -/
theorem entered_unique {j0 j1 k : Nat} (hE0 : Epilogue.Entered P L X g j0)
    (hE1 : Epilogue.Entered P L X g j1) (h0 : j0 ≤ k) (h1 : j1 ≤ k)
    (hk : k ≤ (X.tr g).length) : j0 = j1 := by
  have key : ∀ {a b : Nat}, Epilogue.Entered P L X g a → Epilogue.Entered P L X g b → a ≤ b →
      b ≤ (X.tr g).length → b = a := by
    intro a b ⟨sa, ha, hina⟩ ⟨sb, hb, hinb⟩ hab hbl
    obtain ⟨pos, hr, -, hord, -⟩ := Epilogue.epilogue_weak hpre hX hg ha hina hab hbl hb
    have hs := hr.site.symm.trans hinb.1.site
    cases pos with
    | bar7 => simpa [Epilogue.ord] using hord
    | bar8 =>
      have := Site.bar.inj hs
      exact absurd this (by decide)
    | bar9 =>
      have := Site.bar.inj hs
      exact absurd this (by decide)
    | _ => simp [Epilogue.Pos.site] at hs
  rcases Nat.le_total j0 j1 with h | h
  · exact (key hE0 hE1 h (by omega)).symm
  · exact key hE1 hE0 h (by omega)

end

/-! ### Global writes -/

/-- **A write of global memory by the kernel**: the reference `r` with the footprint `a` is an
element store, the write of a byte of a tensor store of a tile, or the write of a byte of a
tensor store of the final state. -/
inductive GWrite (P : Params) (L : Launch) (X : Execution) (r : AsyncCopy.Ref) (a : Acc) :
    Prop where
  /-- An element store: a thread write at a state of the Store phase. -/
  | elem {g k pc : Nat} {bs : List Byte} {s : D} (hr : r = .thread (g, k))
      (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hσ : At (code L) X g k s)
      (hI : Store.Inv P X g k s)
  /-- The write of slot `(x, y, z)` of a tensor store at a state of the Store phase. -/
  | tile {g k pc al x y z : Nat} {sp : TensorStore.Spec} {s : D}
      (hr : r = .async (g, k) (.write (.store x y z)))
      (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
      (hw : TensorStore.writeLoc sp x y z = some a.loc) (hs : a.size = 1)
      (hσ : At (code L) X g k s) (hI : Store.Inv P X g k s)
  /-- The write of slot `(x, y, z)` of a tensor store of a thread in the epilogue. -/
  | final {g k pc al x y z j0 : Nat} {sp : TensorStore.Spec}
      (hr : r = .async (g, k) (.write (.store x y z)))
      (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
      (hw : TensorStore.writeLoc sp x y z = some a.loc) (hs : a.size = 1)
      (hE : Epilogue.Entered P L X g j0) (hj : j0 ≤ k)

/-- **What a write of the output array determines**: the byte `l` is byte `z` of the output of
token `tok` (of the sequence of thread `g`) and feature `v`, and `g` is the store leader of its
block. -/
structure OutTag (P : Params) (L : Launch) (g : Nat) (l : Loc) (tok : Nat) (v : Fin 128)
    (z : Nat) : Prop where
  lt : tok < P.length (seqOf P g)
  byte : z < 2
  eq : l = (P.outLoc (seqOf P g) (headOf P g) tok v).at z
  lead : g = storeLeader L (g / L.block)

/-- **The byte determines the writer's thread, the token, the feature and the byte index.** -/
theorem outTag_inj (hpre : Pre P L mem0) {g g' tok tok' z z' : Nat} {v v' : Fin 128} {l : Loc}
    (hg : g < L.threads) (hg' : g' < L.threads) (h : OutTag P L g l tok v z)
    (h' : OutTag P L g' l tok' v' z') : g = g' ∧ tok = tok' ∧ v = v' ∧ z = z' := by
  obtain ⟨hs, hh, ht, hv, hz⟩ := Protocol.outLoc_at_inj (headOf_lt hpre hg)
    (headOf_lt hpre hg') h.lt h'.lt h.byte h'.byte (h.eq.symm.trans h'.eq)
  refine ⟨?_, ht, hv, hz⟩
  have h1 := h.lead
  have h2 := h'.lead
  rw [← Store.blockOf_cta hpre g] at h1
  rw [← Store.blockOf_cta hpre g'] at h2
  rw [h1, h2, hs, hh]

/-- An output byte with a tag is a byte of the output of a token of the batch. -/
theorem OutTag.output (hpre : Pre P L mem0) (hg : g < L.threads) {l : Loc} {tok z : Nat}
    {v : Fin 128} (h : OutTag P L g l tok v z) : P.OutputByte l :=
  ⟨_, seqOf_lt hpre g, _, headOf_lt hpre hg, tok, h.lt, v, z, h.byte, h.eq⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The tag of an element store**, for a byte it covers. -/
theorem elem_tag {k pc : Nat} {a : Acc} {bs : List Byte} {s : D} {l : Loc}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) (hc : a.Covers l) :
    ∃ t row c, ∃ j : Fin 8, ∃ z, ∃ hv : 8 * c + j.val < 128,
      OutTag P L g l (16 * t + row) ⟨8 * c + j.val, hv⟩ z ∧ row < 16 ∧
      P.length (seqOf P g) < 16 * t + 16 ∧
      ((X.tr g).take k).countP Store.isGWrite = 8 * (16 * row + c) + j.val := by
  obtain ⟨t, row, c, j, rfl, hpart, hrow, hc16, hlead, hcnt⟩ := elem_at hpre hX hg he hσ hI
  have hj := j.isLt
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only [Store.wrAcc] at h1 h2 h3 h4
  refine ⟨t, row, c, j, l.addr - (P.outputBase + 256 * ((firstToken P.length (seqOf P g) +
    (16 * t + row)) * P.heads + headOf P g) + 2 * (8 * c + j.val)), by omega,
    ⟨by omega, by omega, ?_, hlead⟩, by omega, hpart, hcnt⟩
  obtain ⟨sp, ct, ad⟩ := l
  simp only at h1 h2 h3 h4
  subst h1 h2
  simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-- **The tag of a slot of a tensor store of a tile.** -/
theorem tile_tag {k pc al x y z : Nat} {sp : TensorStore.Spec} {s : D} {l : Loc}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hσ : At (code L) X g k s)
    (hI : Store.Inv P X g k s) (hw : TensorStore.writeLoc sp x y z = some l) :
    ∃ t, ∃ i : Fin 16, ∃ hv : 8 * i.val + x < 128,
      OutTag P L g l (16 * t + y) ⟨8 * i.val + x, hv⟩ z ∧ x < 8 ∧ y < 16 ∧
      16 * t + 16 ≤ P.length (seqOf P g) ∧
      ((X.tr g).take k).countP Store.isTStore = 16 * t + i.val := by
  obtain ⟨t, i, rfl, hfull, hlead, hcnt⟩ := tile_at hpre hX hg he hσ hI
  obtain ⟨hx, hy, hz⟩ := Store.tileSpec_lt (.inl hw)
  have hi := i.isLt
  rw [(Store.tileSpec_slot hpre hg hi hfull hx hy hz).1] at hw
  exact ⟨t, i, by omega, ⟨by omega, hz, (Option.some.inj hw).symm, hlead⟩, hx, hy, hfull, hcnt⟩

omit hg in
/-- **Every byte a global write covers is an output byte or a byte of the final state.** -/
theorem GWrite.frame {r : AsyncCopy.Ref} {a : Acc} {l : Loc} (h : GWrite P L X r a)
    (hc : a.Covers l) : P.OutputByte l ∨ P.StateByte l := by
  cases h with
  | elem hr he hσ hI =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨t, row, c, j, z, hv, htag, -⟩ := elem_tag hpre hX hg he hσ hI hc
    exact .inl (htag.output hpre hg)
  | tile hr he hw hs hσ hI =>
    have hg := Frame.lt_of_get hX he
    rw [Protocol.covers_one hs hc] at hw
    obtain ⟨t, i, hv, htag, -⟩ := tile_tag hpre hX hg he hσ hI hw
    exact .inl (htag.output hpre hg)
  | final hr he hw hs hE hj =>
    have hg := Frame.lt_of_get hX he
    rw [Protocol.covers_one hs hc] at hw
    exact .inr (Epilogue.ts_writes_state hpre hX hg hE hj he hw)

omit hg in
/-- A global write is to global memory. -/
theorem GWrite.global {r : AsyncCopy.Ref} {a : Acc} (h : GWrite P L X r a) :
    a.loc.space = .global := by
  cases h with
  | elem hr he hσ hI =>
    obtain ⟨t, row, c, j, rfl, -⟩ := elem_at hpre hX (Frame.lt_of_get hX he) he hσ hI
    rfl
  | tile hr he hw hs hσ hI => exact Execution.store_writeLoc_global hw
  | final hr he hw hs hE hj => exact Execution.store_writeLoc_global hw

omit hg in
/-- **Two global writes that cover one byte are one operation.** -/
theorem GWrite.unique {r r' : AsyncCopy.Ref} {a b : Acc} {l : Loc} (h : GWrite P L X r a)
    (h' : GWrite P L X r' b) (hc : a.Covers l) (hc' : b.Covers l) : r = r' := by
  cases h with
  | elem hr he hσ hI =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨t, row, c, j, z, hv, htag, hrow, hpart, hcnt⟩ := elem_tag hpre hX hg he hσ hI hc
    cases h' with
    | elem hr' he' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      obtain ⟨t', row', c', j', z', hv', htag', hrow', hpart', hcnt'⟩ :=
        elem_tag hpre hX hg' he' hσ' hI' hc'
      obtain ⟨rfl, htok, hfe, -⟩ := outTag_inj hpre hg hg' htag htag'
      have hfe' : 8 * c + j.val = 8 * c' + j'.val := congrArg Fin.val hfe
      have hj := j.isLt
      have hj' := j'.isLt
      have hk := same_count he he' (c := Store.isGWrite)
        (decide_eq_true ((GWrite.elem rfl he hσ hI).global hpre hX))
        (decide_eq_true ((GWrite.elem rfl he' hσ' hI').global hpre hX))
        (by rw [hcnt, hcnt']; omega)
      rw [hr, hr', hk]
    | tile hr' he' hw' hs' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      obtain ⟨t', i', hv', htag', hx', hy', hfull', -⟩ := tile_tag hpre hX hg' he' hσ' hI' hw'
      obtain ⟨rfl, htok, -, -⟩ := outTag_inj hpre hg hg' htag htag'
      omega
    | final hr' he' hw' hs' hE' hj' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      exact (not_output_state hpre (htag.output hpre hg)
        (Epilogue.ts_writes_state hpre hX hg' hE' hj' he' hw')).elim
  | tile hr he hw hs hσ hI =>
    have hg := Frame.lt_of_get hX he
    rw [Protocol.covers_one hs hc] at hw
    obtain ⟨t, i, hv, htag, hx, hy, hfull, hcnt⟩ := tile_tag hpre hX hg he hσ hI hw
    cases h' with
    | elem hr' he' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      obtain ⟨t', row', c', j', z', hv', htag', hrow', hpart', -⟩ :=
        elem_tag hpre hX hg' he' hσ' hI' hc'
      obtain ⟨rfl, htok, -, -⟩ := outTag_inj hpre hg hg' htag htag'
      omega
    | tile hr' he' hw' hs' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      obtain ⟨t', i', hv', htag', hx', hy', hfull', hcnt'⟩ :=
        tile_tag hpre hX hg' he' hσ' hI' hw'
      obtain ⟨rfl, htok, hfe, rfl⟩ := outTag_inj hpre hg hg' htag htag'
      have hfe' : 8 * i.val + _ = 8 * i'.val + _ := congrArg Fin.val hfe
      have hk := same_count he he' (c := Store.isTStore) rfl rfl
        (by rw [hcnt, hcnt']; omega)
      obtain rfl : _ = _ := show _ = _ from (by omega : _ = _)
      rw [hr, hr', hk]
      congr 3 <;> omega
    | final hr' he' hw' hs' hE' hj' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      exact (not_output_state hpre (htag.output hpre hg)
        (Epilogue.ts_writes_state hpre hX hg' hE' hj' he' hw')).elim
  | @final g k pc al x y z j0 sp hr he hw hs hE hj =>
    have hg := Frame.lt_of_get hX he
    rw [Protocol.covers_one hs hc] at hw
    have hst := Epilogue.ts_writes_state hpre hX hg hE hj he hw
    cases h' with
    | elem hr' he' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      obtain ⟨t', row', c', j', z', hv', htag', -⟩ := elem_tag hpre hX hg' he' hσ' hI' hc'
      exact (not_output_state hpre (htag'.output hpre hg') hst).elim
    | tile hr' he' hw' hs' hσ' hI' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      obtain ⟨t', i', hv', htag', -⟩ := tile_tag hpre hX hg' he' hσ' hI' hw'
      exact (not_output_state hpre (htag'.output hpre hg') hst).elim
    | @final g' k' pc' al' x' y' z' j1 sp' hr' he' hw' hs' hE' hj' =>
      have hg' := Frame.lt_of_get hX he'
      rw [Protocol.covers_one hs' hc'] at hw'
      obtain ⟨sq, hsq, hd, hhd, v, kk, bb, hbb, hl⟩ := hst
      rw [hl] at hw hw'
      obtain ⟨hlead, -, -, -, i, hsp, hx, hy, hkk, hz⟩ :=
        Epilogue.ts_state hpre hX hg hE hj hhd hbb he hw
      obtain ⟨hlead', -, -, -, i', hsp', hx', hy', hkk', hz'⟩ :=
        Epilogue.ts_state hpre hX hg' hE' hj' hhd hbb he' hw'
      obtain rfl : g = g' := hlead.trans hlead'.symm
      obtain ⟨i1, -, hk1, -, -, hsp1, -⟩ := Epilogue.ts_in hpre hX hg hE hj he
      obtain ⟨i2, -, hk2, -, -, hsp2, -⟩ := Epilogue.ts_in hpre hX hg hE' hj' he'
      have hinj : ∀ {u w : Nat}, Epilogue.finalSpec P L g u = Epilogue.finalSpec P L g w →
          u = w := by
        intro u w huw
        have := congrArg (fun sp : TensorStore.Spec => sp.sharedBase.addr) huw
        simp only [Epilogue.finalSpec] at this
        omega
      have e1 : i.val = i1.val := hinj (hsp.symm.trans hsp1)
      have e2 : i'.val = i2.val := hinj (hsp'.symm.trans hsp2)
      have hkl : k ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1
      have hkl' : k' ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp he').1
      have hii : i.val = i'.val := by omega
      have hent : j0 = j1 := by
        rcases Nat.le_total k k' with hle | hle
        · exact entered_unique hpre hX hg hE hE' (hj.trans hle) hj' hkl'
        · exact entered_unique hpre hX hg hE hE' hj (hj'.trans hle) hkl
      obtain rfl : k = k' := by omega
      obtain rfl : x = x' := by omega
      obtain rfl : y = y' := by omega
      obtain rfl : z = z' := by omega
      rw [hr, hr']

end

/-! ### The classes of an intent -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **No event of the kernel is an `nc` read.** -/
theorem no_nc {i : EvId} {a : Acc} {bs : List (Option Byte)} (h : X.NcReads i a bs) : False := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := h
  have hm := memEv hpre hX he (fun f h => by cases h)
  cases hm with
  | quiet h => exact h.1 a rfl

/-- **The three classes of a memory operation**: its footprint is in the window of the issuing
thread; or it is a read of launch input bytes of global memory; or it is a global write. -/
theorem intent_class {r : AsyncCopy.Ref} {a : Acc} {w : Bool} (hi : X.Intent r a w) :
    InWin P L r.issuer.1 a.loc a.size ∨
      (a.loc.space = .global ∧ w = false ∧ ∀ l, a.Covers l → Input P mem0 l) ∨
      (w = true ∧ GWrite P L X r a) := by
  rcases r with ⟨g, k⟩ | ⟨⟨g, k⟩, p⟩
  · -- a thread access
    rcases intent_thread hi with ⟨pc, bs, he, rfl⟩ | ⟨pc, bs, he, rfl⟩ | ⟨pc, old, new, he⟩
    · have hm := memEv hpre hX he (fun f h => by cases h)
      cases hm with
      | quiet h => exact absurd rfl (h.1 a)
      | rdWin h => exact .inl h
      | rdIn hs h => exact .inr (.inl ⟨hs, rfl, h⟩)
    · have hm := memEv hpre hX he (fun f h => by cases h)
      cases hm with
      | quiet h => exact absurd rfl (h.1 a)
      | wrWin h => exact .inl h
      | wrElem hσ hI hs => exact .inr (.inr ⟨rfl, .elem rfl he hσ hI⟩)
    · have hm := memEv hpre hX he (fun f h => by cases h)
      cases hm with
      | quiet h => exact absurd rfl (h.1 a)
  · -- a stage of an asynchronous operation
    obtain ⟨hw, hf⟩ := hi
    have hg : ∀ {e : Event}, X.get (g, k) = some e → g < L.threads :=
      fun he => Frame.lt_of_get hX he
    rcases footprint_cases hf with
      ⟨pc, al, sp, x, y, z, he, hs, hp⟩ | ⟨pc, al, sp, x, y, z, he, hs, hp⟩ | ⟨e, he, h1, h2⟩
    · have hm := memEv hpre hX he (fun f h => by cases h)
      cases hm with
      | quiet h => exact absurd rfl (h.2.2.1 al sp)
      | load hsh hrd hwr =>
        rcases hp with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
        · refine .inr (.inl ⟨Execution.tensor_readLoc_global hl, hw, fun l hc => ?_⟩)
          obtain rfl := Protocol.covers_one hs hc
          exact hrd x y z _ hl
        · exact .inl (hs ▸ hwr x y z _ hl)
    · have hm := memEv hpre hX he (fun f h => by cases h)
      cases hm with
      | quiet h => exact absurd rfl (h.2.2.2 al sp)
      | tile hσ hI =>
        rcases hp with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hred⟩
        · exact .inl (hs ▸ tile_read_win hpre hX (hg he) he hσ hI hl)
        · exact .inr (.inr ⟨hw, .tile rfl he hl hs hσ hI⟩)
        · rw [tile_reduce hpre hX (hg he) he hσ hI] at hred
          cases hred
      | final hE hj =>
        rcases hp with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hred⟩
        · exact .inl (hs ▸ final_read_win hpre hX (hg he) he hE hj hl)
        · exact .inr (.inr ⟨hw, .final rfl he hl hs hE hj⟩)
        · rw [final_reduce hpre hX (hg he) he hE hj] at hred
          cases hred
    · obtain ⟨e', he', ha'⟩ := asyncFootprint_asyncOf hf
      obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
      have hne : ∀ f, e'.kind ≠ .ub f := by
        intro f hk
        obtain ⟨pc, kd⟩ := e'
        simp only at hk
        subst hk
        exact ha'.elim
      have hm := memEv hpre hX he hne
      cases hm with
      | quiet h => exact absurd ha' (h.2.1 a)
      | rdWin h => exact ha'.elim
      | rdIn hs h => exact ha'.elim
      | wrWin h => exact ha'.elim
      | wrElem hσ hI hs => exact ha'.elim
      | load hsh hrd hwr => exact absurd rfl (h1 _ _)
      | tile hσ hI => exact absurd rfl (h2 _ _)
      | final hE hj => exact absurd rfl (h2 _ _)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct

end
end

section

public section

/-!
# Assembly, group A: barriers, mbarrier initialization, lifetimes

Three of the seven contracts of the protocol layer (`Proof/Protocol/Export.lean: Facts`), for
every consistent execution of the kernel under the precondition:

    theorem barFacts  (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        Protocol.BarFacts L X (ctaTiles P)
    theorem initFacts (hpre) (hX) : Protocol.InitFacts L X
    theorem lifeFacts (hpre) (hX) : Protocol.LifeFacts L X (ctaTiles P)

No other hypothesis remains. `ctaTiles P c` is the number of 16-token tiles of thread block
`c`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem computeOwesA (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsA.ComputeOwes P L X where
  bar8 hs hI he hpc := by
    obtain ⟨-, hm, ⟨hA, -⟩ | ⟨t, -, h1, h2, -, -, h8, ht⟩⟩ :=
      Compute.Proto.bar_compute hpre hX hs hI he
    · have hsite : _ = Site.bar 5 := hA.1.site
      rw [hsite] at hpc
      exact absurd hpc (by decide)
    · exact ⟨h1, h2, hm, by rw [h8]; exact ht⟩
  mbar hs hI he hm := Compute.Proto.mbar_own hpre hX hs hI he hm

private theorem storeOwesA (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsA.StoreOwes P L X where
  mbar hs hI he hm := by
    obtain ⟨b, hb, -⟩ := Store.use_ev_store hpre hX (Frame.lt_of_get hX he) he hs hI hm
    exact ⟨b, hb⟩
  store_wait h0 hin hk0 he hs hI hsj ho :=
    (Store.store_wait_left hpre hX (Frame.lt_of_get hX he) ⟨_, h0, hin⟩ hk0 he hs hI hsj ho).2

/-- **The barrier contract** (`bar.sync 0` and the named barrier `bar.sync 8, 128`) for every
consistent execution. -/
theorem barFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    BarFacts L X (ctaTiles P) :=
  FactsA.barFacts_of hpre hX (computeOwesA hpre hX)

/-- **The contract on the initialization and the use of the eleven mbarriers** for every
consistent execution. -/
theorem initFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    InitFacts L X :=
  FactsA.initFacts_of hpre hX (computeOwesA hpre hX) (storeOwesA hpre hX)

/-- **The lifetime contract** (asynchronous uses of shared memory end before the block exits)
for every consistent execution. -/
theorem lifeFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    LifeFacts L X (ctaTiles P) :=
  FactsA.lifeFacts_of hpre hX (storeOwesA hpre hX)

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

public section

/-!
# Assembly, group B: the rings and the state copy

Four of the seven contracts of the protocol layer (`Proof/Protocol/Export.lean: Facts`), for
every consistent execution of the kernel under the precondition:

    theorem loadFacts     (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        Protocol.LoadFacts L X
    theorem storeFacts    (hpre) (hX) : Protocol.StoreFacts L X
    theorem stateFacts    (hpre) (hX) : Protocol.StateFacts L X
    theorem stateAccFacts (hpre) (hX) : Protocol.StateAccFacts L X

and the seven together, with the three theorems of `FactsA.lean` (`barFacts`, `initFacts`,
`lifeFacts`: barrier events, mbarrier initialization, exits):

    theorem facts (hpre) (hX) : Protocol.Facts P L X

No other hypothesis remains.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem computeOwesB (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsB.ComputeOwes P L X where
  kinds _ _ _ _ hs hI he := Compute.Proto.kinds_compute hpre hX hs hI he
  poll _ _ _ _ hs hI he := by
    obtain ⟨hacq, -, -, t, -, ⟨-, -, hm, hq, hp⟩ | ⟨-, -, hm, hq, hp⟩⟩ :=
      Compute.Proto.wait_compute hpre hX hs hI he
    · exact ⟨hacq, .inr ⟨Compute.stage2 t, hm, by rw [hp, hq]; omega⟩⟩
    · exact ⟨hacq, .inl ⟨Compute.stage3 t, hm, by rw [hp, hq]; omega⟩⟩
  arrive _ _ _ _ hs hI he := by
    obtain ⟨h1, h2, h3, -, -, t, -, ⟨-, -, hm, ha, hp⟩ | ⟨-, -, hm, ha, hp⟩⟩ :=
      Compute.Proto.arrive_compute hpre hX hs hI he
    · exact ⟨h1, h2, h3, .inr ⟨Compute.stage2 t, hm, by rw [ha, hp]⟩⟩
    · exact ⟨h1, h2, h3, .inl ⟨Compute.stage3 t, hm, by rw [ha, hp]⟩⟩
  in_fence hg _ h0 hin hs hI he hacc _ _ hie :=
    Compute.Proto.in_fence hpre hX hg h0 hin hs hI hacc hie he
  out_fence hg _ h0 hin hs hI he hacc _ _ hie :=
    Compute.Proto.out_fence hpre hX hg h0 hin hs hI hacc hie he
  acc_phase _ _ _ _ hs hI hacc hcov hl :=
    let ⟨h1, h2, _⟩ := Compute.Proto.stateAcc_own hpre hX hs hI hacc hcov hl
    ⟨h1, h2⟩
  acc_owner _ _ _ _ hs hI _ _ _ _ hs' hI' ha hb _ hca hcb hl :=
    Compute.Proto.stateAcc_owner hpre hX hs hI hs' hI' ha hb hca hcb hl

/-- **The contract of the load pipeline** (three stages; per stage a "full" mbarrier fed by the
load leader's arrival and 70 tensor loads, and an "empty" mbarrier fed by the 128 compute
threads) for every consistent execution. -/
theorem loadFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    LoadFacts L X :=
  FactsB.loadFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the store pipeline** (two stages; per stage a "full" mbarrier fed by the
128 compute threads and an "empty" mbarrier fed by the store leader) for every consistent
execution. -/
theorem storeFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StoreFacts L X :=
  FactsB.storeFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the state mbarrier** (the one-shot barrier of the sixteen tensor loads of
the initial state) for every consistent execution. -/
theorem stateFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StateFacts L X :=
  FactsB.stateFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract on the accesses of the bfloat16 state copy `state_acc`** (only threads
touch it; in the conversion loop and in the tile loop; each byte by one thread per phase) for
every consistent execution. -/
theorem stateAccFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StateAccFacts L X :=
  FactsB.stateAccFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the exports layer** (`Protocol.Facts`: the seven structures of thread
facts of the protocol layer) for every consistent execution: the three structures of group A
(`FactsA.lean`) and the four above. -/
theorem facts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    Facts P L X :=
  FactsB.facts_of hpre hX (computeOwesB hpre hX) (barFacts hpre hX) (initFacts hpre hX)
    (lifeFacts hpre hX)

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

end

section

public section

/-!
# No sixteen-byte write of a compute thread before its first matrix event

A *compute thread* is a thread with index below 128 in its thread block. A *matrix event* is
the event of a warp-wide matrix instruction (`ldmatrix`, `stmatrix`, `movmatrix`, `mma.sync`);
`WarpMatrix.ordinal X g k` counts the matrix events of thread `g` before position `k` of its
trace.

The value layer's read-back of the rows of the bfloat16 state copy (`Values/AccRows.lean`)
identifies the last write of a row as the row write of an `stmatrix` of the tile loop. For that
it must exclude every earlier write of sixteen bytes by the same thread. This file proves the
exclusion, by one case split over the phases of the thread's run (`Assembly.Stage`) and the
closed-form event of each phase:

* the startup phase and the CarryLoad phase make no write;
* the Conversion phase writes two bytes at a time (one bfloat16 element);
* the epilogue writes four bytes at a time (one word of the final state);
* a write of the tile loop is the row write of an `stmatrix`, the second event of the
  instruction: the instruction's own matrix event comes before it (`wr_mat`).

`earlyWrite` is the statement for one event, `earlyWrites` the form the value layer consumes.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace TileHyps

/-- At the row write of an `stmatrix` (position `n` of a tile) the thread has made at least one
matrix event of the tile: the instruction's own. -/
theorem wr_mat : ∀ n < 268, Compute.Proto.isWr (Compute.skOf n) = true →
    1 ≤ Compute.matOf n := by decide +kernel

/-- **A write of a compute thread before its first matrix event is not a write of sixteen
bytes.** -/
theorem earlyWrite (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {k : Nat} {e : Event} {a : Acc} {bs : List Byte} (hc : tid g < 128)
    (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs)
    (h0 : WarpMatrix.ordinal X g k = 0) : a.size ≠ 16 := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he fun f h => by rw [hk] at h; cases h
  cases hst with
  | startup hI =>
    rcases Startup.event_at hpre hX hg he hσ with ⟨pos, hr, -, hev⟩ | h
    · rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Startup.Ev] at hev
      · obtain ⟨inst, ld, rfl⟩ := hev
        cases hk
      · obtain ⟨v, ok, rfl⟩ := hev
        cases hk
      · subst hev
        cases hk
      · subst hev
        cases hk
      · subst hev
        cases hk
      · obtain ⟨i, hi, bs', hbs, rfl⟩ := hev
        cases hk
      · subst hev
        cases hk
      · subst hev
        cases hk
      · obtain ⟨ok, rfl⟩ := hev
        cases hk
    · exact absurd h hI.inv.not_left
  | conversion _ _ hI =>
    obtain ⟨pos, hr, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    cases pos with
    | fence =>
      rw [show e = _ from hev] at hk
      cases hk
    | ld j u =>
      obtain ⟨bs', -, rfl⟩ := hev
      cases hk
    | st j u =>
      rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
      · cases hk
        exact (by decide : (2 : Nat) ≠ 16)
      · cases hk
    | bar j =>
      rw [show e = _ from hev] at hk
      cases hk
  | carryLoad _ _ hI =>
    obtain ⟨pos, hr, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    cases pos with
    | ld j =>
      obtain ⟨bs', -, rfl⟩ := hev
      cases hk
    | fence =>
      rw [show e = _ from hev] at hk
      cases hk
  | compute _ _ _ _ hI =>
    obtain ⟨pos, hR, hled, -, -⟩ := hI
    have hev := Compute.Proto.ev_at hpre hX hR hσ he
    cases pos with
    | entry =>
      rw [show e = _ from hev] at hk
      cases hk
    | tile t n =>
      have hn : n < 268 := hR.facts.pos
      have hmat := Compute.Vals.mats_tile hled
      rcases Compute.Proto.pos_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h264⟩
      · obtain ⟨ok, rfl⟩ := Compute.Proto.evAt_0.mp hev
        cases hk
      · obtain ⟨ok, rfl⟩ := Compute.Proto.evAt_1.mp hev
        cases hk
      · rw [Compute.Proto.evAt_264.mp hev] at hk
        cases hk
      · rw [Compute.Proto.evAt_265.mp hev] at hk
        cases hk
      · rw [Compute.Proto.evAt_266.mp hev] at hk
        cases hk
      · rw [Compute.Proto.evAt_267.mp hev] at hk
        cases hk
      · rw [Compute.Proto.evAt_body h2 h264] at hev
        by_cases ha : (Compute.Proto.addrOf n).2.2 = 0
        · rw [ite_eq_left ha] at hev
          rcases hev with ⟨op, own, recv, h⟩ | ⟨f, h⟩
          · rw [hk] at h
            cases h
          · rw [hk] at h
            cases h
        · rw [ite_eq_right ha] at hev
          rcases hev with ⟨bs', h, -⟩ | ⟨bs', -, hwr⟩
          · rw [hk] at h
            cases h
          · have := wr_mat n hn hwr
            omega
  | producer hr _ _ _ _ =>
    have := (warp_eq4_iff g).mp hr
    omega
  | store hr _ _ _ _ _ =>
    have := (warp_eq5_iff g).mp hr
    omega
  | epilogue past hj _ hI =>
    obtain ⟨pos, hr, hon, -, -, -, hex⟩ := Epilogue.event_at hpre hX hg he hσ (hI hub)
    cases pos with
    | st j =>
      rcases hex with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
      · cases hk
        exact (by decide : (4 : Nat) ≠ 16)
      · cases hk
    | ts i =>
      rw [show e = _ from hex] at hk
      cases hk
    | bar7 =>
      rw [show e = _ from hex] at hk
      cases hk
    | fence =>
      rw [show e = _ from hex] at hk
      cases hk
    | bar8 =>
      rw [show e = _ from hex] at hk
      cases hk
    | commit =>
      rw [show e = _ from hex] at hk
      cases hk
    | bwait =>
      rw [show e = _ from hex] at hk
      cases hk
    | bar9 =>
      rw [show e = _ from hex] at hk
      cases hk
    | exit =>
      rw [show e = _ from hex] at hk
      cases hk

/-- **No lane of a compute warp writes sixteen bytes before its first matrix event**: the form
of `earlyWrite` for lane `l` of the compute warp `w` of thread block `c`. -/
theorem earlyWrites (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ c w, c < L.grid → w < 4 → ∀ l < 32, ∀ k pc a bs,
      WarpMatrix.ordinal X (c * L.block + 32 * w + l) k = 0 →
      X.get (c * L.block + 32 * w + l, k) = some ⟨pc, .wr a bs⟩ → a.size ≠ 16 := by
  intro c w _ hw l hl k pc a bs h0 he
  refine earlyWrite hpre hX ?_ he rfl h0
  rw [hpre.block]
  unfold tid
  omega

end TileHyps

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The outputs of a tile, from the claim of the tile induction

The field `stage` of `Protocol.OutContent P L X O` (`Proof/Protocol/ResultGlue.lean`) says:
for a byte of a live row of the output buffer of tile `b` (offset `off < 4096` of output
buffer `b % 2` of the thread block of sequence `s` and head `h`; the row `off % 256 / 16` is a
token of the sequence), the last write event of a compute thread `ga` that covers the byte and
has `b / 2` arrivals on the "full" mbarrier of that buffer before it carries the byte
`outStage P s h b off`: the byte `off % 2` of the bfloat16 payload of the specified output of
token `16 * b + off % 256 / 16` and value channel `8 * (off / 256) + off % 16 / 2`.

`outContent_stage` proves the field, for any `O`, from the precondition, consistency and the
conclusion `Values.TileClaim` of the tile value induction. It is in fact proved for EVERY write
event of a compute thread with these two properties (the hypotheses "it is the last one" and
"the thread is the owner `O.out` names" are not used).

Words. A *compute thread* is a thread whose index in its thread block (`tid`) is below 128; it
is lane `tid % 32` of the compute warp `tid / 32` of its block. A *tile* is 16 consecutive
tokens of the block's sequence. A *followed state* of a thread at position `k` is the state of
its machine before its event `k` (`Frame.stateAt (code L) X g k = some (some d)`). The
*ordinal* `WarpMatrix.ordinal X g k` is the number of warp matrix events among the first `k`
events of the thread; a tile has 182 of them. An `stmatrix` instruction is two events of a
lane: its warp matrix event, in which the lane receives 16 bytes (a *row*), and the *row write*
of these bytes to shared memory (the machine's site `matrixStoreWr j row` for the `j`-th
`stmatrix` of the tile, which holds the row).

The proof has two halves.

* **Where the write is** (`TileOut.out_write`, reference layer). The write event fires from a
  followed state in a stage of the chain of the phases (`event_stage`). A write is fired only
  at a store instruction or at the row write of an `stmatrix` (`Ref/Kinds: wr_site`), and the
  instruction decides the phase:
  - a store of the conversion loop writes two bytes of the bfloat16 state copy, the first 32768
    bytes of the window (`Conversion.access_conversion`): it covers no byte of an output buffer;
  - an element store of a partial tile is at an instruction of the store warp, not of a compute
    thread;
  - a store of the final state is in the epilogue, where the thread has arrived on the "full"
    mbarrier of buffer `b % 2` once for every tile that uses the buffer (the exit ledger of the
    Compute phase and `Epilogue.arrivals_in`): more than `b / 2` times, since tile `b` is one of
    them (`Protocol.div_lt_uses`);
  - the row write of the `j`-th `stmatrix` of a tile `t` is at the offset `Values.storeOff`
    (`Compute.Vals.storeRow_compute`): inside the bfloat16 state copy for `j ≥ 2`, and for
    `j < 2` at offset `86912 + 4096 * (t % 2) + 512 * j + 1024 * (tid / 32) + 16 * (tid % 32)`,
    with `t / 2` arrivals on the "full" mbarrier of buffer `t % 2` before it (the ledger of the
    Compute phase). So `t % 2 = b % 2` and `t / 2 = b / 2`: the tile is `b`, and the thread has
    made `182 * b + 125 + j` matrix events.
* **What it writes** (value layer). Inside a tile the state satisfies the invariant of the
  induction at one of the program points of its count (`TileClaim.inside`). At the site
  `matrixStoreWr j row` that point is the row write of the `j`-th `stmatrix`, which says that
  `row` is the row of the store's source for the real arrays of the tile (`TileOut.row_of`):
  for `j < 2` the bfloat16 payloads of the outputs of token row `lane % 16` and of the eight
  value channels `16 * (2 * warp + j) + 8 * (lane / 16) + i` (`TileOut.row_byte`). The arrays of
  the tile compute the specified outputs in the live rows (`Values.tileInputs_output`).

The layout facts used are closed checks on the generated tables (`TileOut.storeOff_table`,
`stWr_table`, `store_site_pc`), by evaluation in the kernel.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses Owners OutLast outByte outStage blockOf stageOf
  computeThread)
open PTX.Kernels.FlashKdaFwd.Math.Fragments (Inputs halfBase)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace TileOut

/-! ### Closed checks on the tables -/

/-- **The store sites by family**: the ten stores of the conversion loop are at instructions
388 to 620, the eight element stores of a partial tile at 2945 to 3112 (the store warp's loop),
the 128 stores of the final state after 3113 (the epilogue). -/
theorem store_site_pc : ∀ j : Fin 146,
    (387 < (Site.store j).pc ∧ (Site.store j).pc ≤ 620) ∨
    (2944 < (Site.store j).pc ∧ (Site.store j).pc ≤ 3112) ∨ 3113 < (Site.store j).pc := by
  decide +kernel

/-- The row writes of the `stmatrix` instructions are at instructions of the compute loop. -/
theorem stWr_site_pc (j : Fin 18) (row : List (Option Byte)) :
    2105 < (Site.matrixStoreWr j row).pc ∧ (Site.matrixStoreWr j row).pc ≤ 2944 := by
  have h : ∀ j : Fin 18,
      2105 < (Site.matrixStoreWr j []).pc ∧ (Site.matrixStoreWr j []).pc ≤ 2944 := by
    decide +kernel
  exact h j

/-- **The position of a row write in its tile** (`Compute.skTab`: the 268 positions of a tile)
is before the tile's two arrivals, and for the first two `stmatrix` (the outputs) the lane has
made some but not all of the tile's 182 matrix events there. -/
theorem stWr_table : ∀ j : Fin 18, Compute.skTab.idxOf (.stWr j) < 264 ∧
    (j.val < 2 → 0 < Compute.matOf (Compute.skTab.idxOf (.stWr j)) ∧
      Compute.matOf (Compute.skTab.idxOf (.stWr j)) < 182) := by
  decide +kernel

/-- **Where the `j`-th `stmatrix` writes its row** (`Values.storeOff`, an offset in the block's
window), for the output buffer `p` and the thread of index `x` in its block: the first two
write a row of the output buffer, at `512 * j + 1024 * (x / 32) + 16 * (x % 32)` in it; the
sixteen others write a row of the bfloat16 state copy (the first 32768 bytes). -/
theorem storeOff_table : ∀ j : Fin 18, ∀ p < 2, ∀ x < 128,
    (j.val < 2 ∧ Values.storeOff j p x =
      86912 + 4096 * p + 512 * j.val + 1024 * (x / 32) + 16 * (x % 32)) ∨
    (2 ≤ j.val ∧ Values.storeOff j p x + 16 ≤ 32768) := by
  decide +kernel

/-- The offset of a row write depends on the tile only through its output buffer. -/
theorem storeOff_mod (j b x : ℕ) : Values.storeOff j b x = Values.storeOff j (b % 2) x := by
  unfold Values.storeOff
  rw [Nat.mod_mod]

/-- The first two `stmatrix` of a tile write its outputs: value blocks 0 and 1 of the warp. -/
theorem storeSrc_out : ∀ j : Fin 18, j.val < 2 → Values.storeSrc j = .out j.val := by decide

/-! ### Counts -/

/-- **The arrivals on the "full" mbarrier of the output buffer of tile `b`**, read off a ledger
of the Compute phase whose arrival count is that of `n` tiles: one per tile below `n` that uses
the buffer. -/
theorem af_stage {c n b a1 a2 a3 a5 a6 : ℕ} {es : List Event}
    (h : Compute.ledOf L c es = Compute.ledAt a1 a2 a3 n a5 a6) :
    arrivals ((Bar.storeFull (stageOf b)).loc L c) es = uses 2 n (b % 2) := by
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
  · have hst : stageOf b = (0 : Fin 2) := Fin.ext h0
    rw [hst, h0]
    exact congrArg Compute.Led.af0 h
  · have hst : stageOf b = (1 : Fin 2) := Fin.ext h1
    rw [hst, h1]
    exact congrArg Compute.Led.af1 h

/-- Tile `t` is use number `t / 2` of its output buffer. -/
theorem uses_own (t : ℕ) : uses 2 t (t % 2) = t / 2 := by
  unfold uses
  omega

/-! ### Where the write is -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **A write of a compute thread that covers a byte of the output buffer of tile `b`, with
`b / 2` arrivals on the buffer's "full" mbarrier before it, is the row write of one of the two
output `stmatrix` of tile `b`.** The thread's machine is at the site `matrixStoreWr j row` with
`j < 2`; the bytes written are the row the site holds; the thread has made the matrix events of
`b` tiles and some, not all, of tile `b`; the 16 bytes go to offset
`512 * j + 1024 * (tid / 32) + 16 * (tid % 32)` of the buffer. -/
theorem out_write {g k pc b off : ℕ} {a : Acc} {bs : List Byte} (hc : tid g < 128)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hoff : off < 4096)
    (hcov : a.Covers (outByte L (g / L.block) (b % 2) off)) (hb : b < Compute.tilesOf P g)
    (harr : arrivals ((Bar.storeFull (stageOf b)).loc L (g / L.block)) ((X.tr g).take k) =
      b / 2) :
    ∃ (d : D) (j : Fin 18) (row : List (Option Byte)),
      Frame.stateAt (code L) X g k = some (some d) ∧ d.site = .matrixStoreWr j row ∧
      j.val < 2 ∧ bs = row.reduceOption ∧ WarpMatrix.ordinal X g k / 182 = b ∧
      WarpMatrix.ordinal X g k % 182 ≠ 0 ∧ a.size = 16 ∧
      a.loc.addr = L.sharedBase +
        (86912 + 4096 * (b % 2) + 512 * j.val + 1024 * (tid g / 32) + 16 * (tid g % 32)) := by
  have hg : g < L.threads := Frame.lt_of_get hX he
  have hS := hpre.sharedBase
  obtain ⟨d, hσ, hst, -⟩ := event_stage hpre hX he (fun f h => by cases h)
  obtain ⟨-, -, c3, c4⟩ := hcov
  simp only [outByte] at c3 c4
  rcases wr_site (sounds hpre) hX he hσ rfl with ⟨j, hs⟩ | ⟨j, row, hs⟩
  · rcases store_site_pc j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · -- a store of the conversion loop: two bytes of the bfloat16 state copy
      rw [← hs] at h1 h2
      obtain ⟨j0, s0, -, -, hI⟩ := hst.of_pc_conversion (by omega) (by omega)
      obtain ⟨-, hw⟩ := Conversion.access_conversion hpre hX hg hσ hI (a := a) (w := true)
        (.inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩))
      rcases hw with ⟨hw, -⟩ | ⟨-, el, hel, -, rfl⟩
      · cases hw
      · have hfr := Conversion.wrAddr_frame hpre hel
        simp only at c3 c4
        omega
    · -- an element store of a partial tile: an instruction of the store warp
      rw [← hs] at h1 h2
      obtain ⟨hr, -⟩ := hst.of_pc_store h1 h2
      unfold warp at hr
      unfold tid at hc
      omega
    · -- a store of the final state: all arrivals of the tile loop are made
      rw [← hs] at h1
      obtain ⟨j0, s0, past, hj0, -, -⟩ := hst.of_pc_epilogue (by omega) (.inr h1)
      have hE : Epilogue.Entered P L X g j0 := ⟨s0, past.state, past.into⟩
      have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
      have hkeep := Epilogue.arrivals_in hpre hX hg hE hj0 hlt
        ((Bar.storeFull (stageOf b)).loc L (g / L.block))
      have huse := Protocol.div_lt_uses (n := 2) (by omega) hb
      obtain ⟨j1, s1, -, -, hcase⟩ := past.entry
      rcases hcase with ⟨-, -, hout, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩
      · have hex := af_stage (b := b) hout.2.1
        omega
      · unfold warp at hr
        unfold tid at hc
        omega
      · unfold warp at hr
        unfold tid at hc
        omega
  · -- the row write of an `stmatrix`
    obtain ⟨h1, h2⟩ := stWr_site_pc j row
    rw [← hs] at h1 h2
    obtain ⟨-, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute h1 h2
    obtain ⟨a', hev, hsz, hloc⟩ := Compute.Vals.storeRow_compute hpre hX he hσ hI hs
    obtain ⟨-, hkd⟩ := Event.mk.inj hev
    obtain ⟨rfl, rfl⟩ := Kind.wr.inj hkd
    obtain ⟨t, n, hn, ht, -, hR, hled, -⟩ := Compute.Vals.tile_of hI (by rw [hs]; nofun)
    have hmat := Compute.Vals.mats_tile hled
    have hsk : Compute.skOf n = .stWr j := Compute.Vals.skOf_of_at hR.site (by rw [hs]; rfl)
    have hidx : Compute.skTab.idxOf (.stWr j) = n := by
      rw [← hsk]
      exact Compute.pos_idx n hn
    obtain ⟨hn264, hmatj⟩ := stWr_table j
    rw [hidx] at hn264 hmatj
    have hind : Compute.ind 267 n = 0 := by
      unfold Compute.ind
      split <;> omega
    have haf := af_stage (b := b) (n := t + Compute.ind 267 n) hled
    rw [hind, Nat.add_zero] at haf
    have haddr : a.loc.addr = P.sharedBase +
        Values.storeOff j (WarpMatrix.ordinal X g k / 182 % 2) (tid g) := by
      rw [hloc, ← storeOff_mod, block_mod hpre]
    rcases storeOff_table j (WarpMatrix.ordinal X g k / 182 % 2) (Nat.mod_lt _ (by omega))
      (tid g) hc with ⟨hj, hoffj⟩ | ⟨hj, hoffj⟩
    · obtain ⟨hm0, hm182⟩ := hmatj hj
      have htile : WarpMatrix.ordinal X g k / 182 = t := by omega
      rw [htile] at hoffj haddr
      have hpar : t % 2 = b % 2 := by omega
      rw [← hpar, uses_own] at haf
      have htb : t = b := by omega
      subst htb
      exact ⟨d, j, row, hσ, hs, hj, rfl, htile, by omega, hsz, by omega⟩
    · omega

end

/-! ### What it writes -/

/-- **The row a lane holds at the row write of an `stmatrix`**, from the invariant of the tile
induction: a state at the site `matrixStoreWr j row` that is at a program point of its count
holds the row of the store's source for the arrays of the tile. -/
theorem row_of {x : Inputs} {w l n : ℕ} {d : D} {j : Fin 18} {row : List (Option Byte)}
    (h : Values.SiteOk x w l n d) (hs : d.site = .matrixStoreWr j row) :
    row = (Values.storeSrc j).row x w l := by
  obtain ⟨q, -, hat, -⟩ := h
  have hq : q.1 = .wr j := Values.Pt.shape_inj hat.shape (show (Values.Pt.wr j).Shape d.site from
    ⟨row, hs⟩)
  rw [hq] at hat
  obtain ⟨row', hs', hrow⟩ := hat
  rw [hs] at hs'
  obtain ⟨-, rfl⟩ := Site.matrixStoreWr.inj hs'
  exact hrow

/-- A list of known bytes, with the unknown ones dropped, is the list of the bytes. -/
theorem reduceOption_some {α : Type} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map fun k => some (f k)).reduceOption = (List.range n).map f := by
  simp [List.reduceOption, List.filterMap_map]

/-- The sixteen bytes of the row of lane `l` of four 8 × 8 matrices of bfloat16 payloads: byte
`k` is byte `k % 2` of the payload of element `k / 2` of row `l % 8` of matrix `l / 8`. -/
theorem matRows_bf16 (M : ℕ → ℕ → ℕ → ℝ) (l : ℕ) :
    WarpMatrix.matRows WarpMatrix.bf16Enc M l =
      fun k => some ((Value.float .bf16 (M (l / 8) (l % 8) (k / 2))).byteAt (k % 2)) := rfl

/-- **Byte `i` of the row that lane `l` of warp `w` writes in the output `stmatrix` of value
block `bi`**: byte `i % 2` of the bfloat16 payload of the output of token row `l % 16` and
value channel `16 * (2 * w + bi) + 8 * (l / 16) + i / 2` (column `i / 2` of the half
`halfBase w bi (l / 16)`). -/
theorem row_byte (x : Inputs) (w l bi : ℕ) {i : ℕ} (hi : i < 16) :
    ((Values.StoreSrc.out bi).row x w l).reduceOption[i]? =
      some ((Value.float .bf16
        (Math.Fragments.output x (halfBase w bi (l / 16)) (l % 16) (i / 2))).byteAt (i % 2)) := by
  simp only [Values.StoreSrc.row, Values.StoreSrc.trans, Values.StoreSrc.frag,
    Values.StoreSrc.mat, WarpMatrix.rowPart, Bool.false_eq_true, ↓reduceIte]
  rw [matRows_bf16, reduceOption_some, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Math.Fragments.ofFrag_pairFrag _ _ _ (by omega : i / 2 < 8),
    show l / 8 / 2 = l / 16 by omega, show 8 * (l / 8 % 2) + l % 8 = l % 16 by omega]
  rfl

/-! ### The layout of an output buffer -/

/-- **The byte of a row write, by its offset in the buffer.** A 16-byte write at offset `K` of
an output buffer (the buffer starts at address `B`) that covers the byte at offset `off` covers
it with its byte `i = off - K`, and `i < 16`. -/
theorem offset_split {A B off K : ℕ} (hA : A = B + K) (h3 : A ≤ B + off)
    (h4 : B + off < A + 16) : ∃ i, i < 16 ∧ off = K + i ∧ B + off - A = i :=
  ⟨off - K, by omega, by omega, by omega⟩

/-- **Which output a byte of an output buffer holds.** Lane `l` of warp `w` writes the row of
value block `j` at offset `512 * j + 1024 * w + 16 * l`; its byte `i` is at offset `off`. Then
the token row `off % 256 / 16` of the buffer's layout is `l % 16`, the value channel
`8 * (off / 256) + off % 16 / 2` is column `i / 2` of the half that starts at channel
`halfBase w j (l / 16) = 16 * (2 * w + j) + 8 * (l / 16)`, and the byte of the payload is
`i % 2`. -/
theorem layout {j w l i off : ℕ} (hj : j < 2) (hw : w < 4) (hl : l < 32) (hi : i < 16)
    (h : off = 512 * j + 1024 * w + 16 * l + i) :
    halfBase w j (l / 16) = 8 * ((8 * (off / 256) + off % 16 / 2) % 128 / 8) ∧
      l % 16 = off % 256 / 16 ∧ i / 2 = (8 * (off / 256) + off % 16 / 2) % 128 % 8 ∧
      i % 2 = off % 2 := by
  subst h
  unfold halfBase
  refine ⟨by omega, by omega, by omega, by omega⟩

end TileOut

/-- **The field `stage` of `Protocol.OutContent`**, for any `O`, from the claim of the tile
induction: a write event of a compute thread `ga` of the block of sequence `s` and head `h`
that covers the byte at offset `off` of the output buffer of tile `b`, in a live row of the
tile, and has `b / 2` arrivals on the buffer's "full" mbarrier before it, has there the byte
`off % 2` of the bfloat16 payload of the specified output of token `16 * b + off % 256 / 16`
and value channel `8 * (off / 256) + off % 16 / 2`. (The premises that it is the thread's last
such write and that `O.out` names the thread are not needed.) -/
theorem outContent_stage (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (T : Values.TileClaim P L mem0 X) (O : Owners) :
    ∀ {s h : Nat}, s < P.sequences → h < P.heads → ∀ b off : Nat, off < 4096 →
    16 * b + off % 256 / 16 < P.length s →
    ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out (outByte L (blockOf P s h) (stageOf b).val off) = ga.val →
      OutLast L X (blockOf P s h) (stageOf b) ga (b / 2)
        (outByte L (blockOf P s h) (stageOf b).val off) iw aw bw →
        wbyte aw bw (outByte L (blockOf P s h) (stageOf b).val off) = outStage P s h b off := by
  intro s h hs hh b off hoff hlive ga iw aw bw _ hlast
  obtain ⟨⟨pcw, hget⟩, hcov, hcnt, -⟩ := hlast
  have hblk := hpre.block
  have hga := ga.isLt
  have hgeq : computeThread L (blockOf P s h) ga =
      blockOf P s h * L.block + 32 * (ga.val / 32) + ga.val % 32 := by
    unfold computeThread Protocol.thr
    omega
  have hdiv : computeThread L (blockOf P s h) ga / L.block = blockOf P s h := by
    unfold computeThread Protocol.thr
    rw [hblk]
    omega
  have htid : tid (computeThread L (blockOf P s h) ga) = ga.val := by
    unfold computeThread Protocol.thr tid
    rw [hblk]
    omega
  have hseq : seqOf P (computeThread L (blockOf P s h) ga) = s := by
    unfold seqOf
    rw [← hblk, hdiv]
    exact Protocol.blockOf_mod hs
  have hb : b < Compute.tilesOf P (computeThread L (blockOf P s h) ga) := by
    unfold Compute.tilesOf
    rw [hseq]
    unfold Recurrence.tiles
    omega
  rw [← hdiv] at hcov
  have harr : arrivals ((Bar.storeFull (stageOf b)).loc L
      (computeThread L (blockOf P s h) ga / L.block))
      ((X.tr (computeThread L (blockOf P s h) ga)).take iw) = b / 2 := by
    rw [hdiv]
    exact hcnt
  obtain ⟨d, j, row, hσ, hsite, hj, hbw, hord, hne, hsz, haddr⟩ :=
    TileOut.out_write hpre hX (by rw [htid]; exact hga) hget hoff hcov hb harr
  rw [htid] at haddr
  rw [hgeq] at hσ hord hne
  have hok := T.inside (Protocol.blockOf_lt hpre hs hh) (by omega : ga.val / 32 < 4)
    (Nat.mod_lt _ (by omega)) hσ hne
  rw [hord] at hok
  have hrow := TileOut.row_of hok hsite
  rw [TileOut.storeSrc_out j hj] at hrow
  obtain ⟨-, -, c3, c4⟩ := hcov
  rw [hsz] at c4
  obtain ⟨i, hi, hoffeq, hidx⟩ := TileOut.offset_split
    (A := aw.loc.addr) (B := L.sharedBase + (86912 + 4096 * (b % 2))) (off := off)
    (K := 512 * j.val + 1024 * (ga.val / 32) + 16 * (ga.val % 32))
    (by rw [haddr]; omega) (by rw [Nat.add_assoc]; exact c3) (by rw [Nat.add_assoc]; exact c4)
  have hidx' : (outByte L (blockOf P s h) (stageOf b).val off).addr - aw.loc.addr = i := by
    rw [← hidx, Nat.add_assoc]
    rfl
  obtain ⟨e1, e2, e3, e4⟩ := TileOut.layout hj (by omega : ga.val / 32 < 4)
    (Nat.mod_lt _ (by omega : 0 < 32)) hi hoffeq
  have hout := Values.tileInputs_output (mem0 := mem0) hpre hs hh (b := b)
    (t := off % 256 / 16) (ch := (8 * (off / 256) + off % 16 / 2) % 128)
    (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))) hlive (Nat.mod_lt _ (by decide))
  unfold wbyte outStage
  rw [hidx', hbw, hrow, TileOut.row_byte _ _ _ _ hi, ← hout]
  unfold Values.blockInputs Math.Fragments.outputs
  rw [Protocol.blockOf_mod hs, Protocol.blockOf_div hs, e1, e2, e3, e4]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# What a compute thread reads from a row of the bfloat16 state copy

`ValuesEnds.readBack_acc_of` is the field `acc` of `Values.ReadBack`
(`Proof/Values/Contract.lean`), word for word, given what the Store and the Compute phase owe
(`StoreOwes`, `ComputeOwes`; `ValuesEnds.lean: readBack_acc` is the statement without the
first): a 16-byte read by a compute thread of a row of `state_acc` (the bfloat16 copy of the
state, window offsets 0 to 32767 of the thread's block) returns the bytes of the thread's own
last 16-byte write of that row, or, when it has made none, the bytes that the conversion loop
left there (`Values.accInitByte`: the bfloat16 payloads of the initial state).

It is the protocol layer's read-back `StateAccFacts.acc_read` (`Proof/Protocol/ReadBack.lean`).
That theorem takes eight hypotheses about the accesses of `state_acc`; each is proved here from
the phase that makes the access, found with the case principle of the chain (`Stage.lean`,
`Sites.lean`): the number of `bar.sync 0` before an event and the instruction of its site
decide the phase.

* `hbar` (six `bar.sync 0` before the read), in `readBack_acc_of`: `StateAccFacts.phase` gives
  three or six; with three, a read is of eight bytes (startup) or of four (conversion).
* `hrow` (an access with six before it is a 16-byte row), `acc_row6`: `ComputeOwes.acc_row`
  and `StoreOwes.acc_free`; no access is fired at an instruction of the load loop.
* `hconv` (a write with three before it is two bytes), `conv_size`: the Conversion phase's
  event shape.
* `honce` (a thread writes a byte once in the conversion loop), `conv_once`: the position of a
  conversion store is fixed by its element.
* `hcover` (every byte has a conversion write), `acc_cover`: `BarFacts.peer_bar0` (the owner
  of the byte has made its sixth `bar.sync 0`) and `Conversion.conv_cover`.
* `hcontent` (a conversion write writes `accInitByte`), in `readBack_acc_of`:
  `Values.Ends.acc_content`.
* `hlen`, `hrmw`, in `readBack_acc_of`: `Protocol.write_length`, `Protocol.no_rmw`.

**Words.** A *followed state* of thread `g` at position `k` is the state of the thread's
machine before its `k`-th event. `bar0Before X (g, k)` is the number of `bar.sync 0` events of
thread `g` before position `k`: three in the conversion loop, six in the tile loops.
`X.Access (g, k) a w` says that event `k` of thread `g` is a memory read (`w = false`) or
write (`w = true`) of the footprint `a`. An *element* `el < 16384` of the state is converted by
one thread of each block, its *owner* (`Conversion.convOwner el` is the owner's index in the
block), which writes the two bytes at window offset `2 el`.

Everything is in the namespace `Assembly.ValuesEnds`; the final `readBack_acc` is in
`ValuesEnds.lean`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before Facts UnionFacts StoreCover Owners ctaTiles
  InStateAcc BarFacts no_rmw write_length)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace ValuesEnds

/-! ### Where an access is fired -/

/-- The load sites are at instructions up to 1400 (the offsets array, the conversion loop, the
carry loads) or in the compute and the store loop. -/
theorem load_site_pc : ∀ j : Fin 178,
    (Site.load j).pc ≤ 1400 ∨ (2105 < (Site.load j).pc ∧ (Site.load j).pc ≤ 3112) := by
  decide +kernel

/-- The row reads of the `ldmatrix` instructions are at instructions of the compute loop. -/
theorem mxLoad_site_pc : ∀ j : Fin 44,
    2105 < (Site.matrixLoad j).pc ∧ (Site.matrixLoad j).pc ≤ 3112 := by decide +kernel

/-- **The number of `bar.sync 0` before a followed state, by the instruction of its site**:
`Stage.bar0_bounds` in the protocol layer's notation. -/
theorem stage_bars {k : Nat} {s : D} (hst : Stage P L X g k s) (hub : NoUb X g k) :
    (s.site.pc ≤ 384 → bar0Before X (g, k) ≤ 3) ∧
    (387 ≤ s.site.pc → s.site.pc ≤ 620 → bar0Before X (g, k) = 3) ∧
    (s.site.pc = 621 → bar0Before X (g, k) = 4) ∧
    (621 < s.site.pc → s.site.pc ≤ 1402 → bar0Before X (g, k) = 5) ∧
    (1402 < s.site.pc → s.site.pc ≤ 3113 → bar0Before X (g, k) = 6) ∧
    (3113 < s.site.pc → 7 ≤ bar0Before X (g, k)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hst.bar0_bounds hub
  exact ⟨b1, b2, b3, b4, b5, fun h => (b6 h).1⟩

/-- **A followed state with three `bar.sync 0` before it is in the startup phase or in the
Conversion phase.** -/
theorem stage_bar3 {k : Nat} {s : D} (hst : Stage P L X g k s) (hub : NoUb X g k)
    (hbar : bar0Before X (g, k) = 3) :
    Startup.InvE P X g k s ∨
      ∃ j0 s0, StartupDone P L X g j0 s0 ∧ j0 ≤ k ∧ Conversion.Inv P X g j0 k s := by
  obtain ⟨-, -, -, b4, b5, b6⟩ := stage_bars hst hub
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
  rcases Nat.lt_or_ge s.site.pc 387 with h | h
  · exact .inl (hst.of_pc_startup h)
  · exact .inr (hst.of_pc_conversion h h621)

/-- **A followed state with five `bar.sync 0` before it belongs to a thread that has left the
Conversion phase**: it is in the CarryLoad phase or at the entry of a tile loop. -/
theorem convDone_of_bar5 {k : Nat} {s : D} (hst : Stage P L X g k s) (hub : NoUb X g k)
    (hbar : bar0Before X (g, k) = 5) : ∃ j1 s1, ConversionDone P L X g j1 s1 ∧ j1 ≤ k := by
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := stage_bars hst hub
  cases hst with
  | startup hI =>
    have := b1 (pc_startup hI.inv)
    omega
  | conversion _ _ hI =>
    obtain ⟨h1, h2⟩ := pc_conversion hI
    rcases Nat.lt_or_ge s.site.pc 621 with h | h
    · have := b2 h1 (by omega)
      omega
    · have := b3 (by omega)
      omega
  | carryLoad past hj _ => exact ⟨_, _, past, hj⟩
  | compute _ past hj _ _ =>
    obtain ⟨j1, s1, hc, hlen, -⟩ := past.entry
    exact ⟨j1, s1, hc, by omega⟩
  | producer _ past hj _ _ =>
    obtain ⟨j1, s1, hc, hlen, -⟩ := past.entry
    exact ⟨j1, s1, hc, by omega⟩
  | store _ past hj _ _ _ =>
    obtain ⟨j1, s1, hc, hlen, -⟩ := past.entry
    exact ⟨j1, s1, hc, by omega⟩
  | epilogue _ _ hW _ =>
    obtain ⟨h1, h2⟩ := pc_epilogue hW
    rcases Nat.lt_or_ge 3113 s.site.pc with h | h
    · have := b6 h
      omega
    · have := b5 (by omega) h
      omega

/-- **A thread leaves the startup phase at one position.** -/
theorem startupDone_unique {j j' : Nat} {s s' : D} (h : StartupDone P L X g j s)
    (h' : StartupDone P L X g j' s') : j = j' := by
  have key : ∀ {j j' : Nat} {s s' : D}, StartupDone P L X g j s → StartupDone P L X g j' s' →
      ¬ j < j' := by
    intro j j' s s' h h' hlt
    exact (h'.before j s hlt h.state).inv.not_left (L := L) ⟨j, le_rfl, s, h.state, h.out.1⟩
  have h1 := key h h'
  have h2 := key h' h
  omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **Where a memory access is fired**: at an instruction up to 1400, at one of the compute or
the store loop (2106 to 3112), or after 3113. So not at an instruction of the load loop and
not at a `bar.sync 0` (`Ref/Kinds`: a read is fired at a load site, a write at a store
site). -/
theorem access_pc {k : Nat} {a : Acc} {w : Bool} {s : D} (hacc : X.Access (g, k) a w)
    (hσ : At (code L) X g k s) :
    s.site.pc ≤ 1400 ∨ (2105 < s.site.pc ∧ s.site.pc ≤ 3112) ∨ 3113 < s.site.pc := by
  have h177 := load177_pc
  rcases hacc with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
  · refine rd_site_ind (sounds hpre) hX he hσ rfl
      (P := fun t => t.pc ≤ 1400 ∨ (2105 < t.pc ∧ t.pc ≤ 3112) ∨ 3113 < t.pc)
      (fun j => ?_) (fun j v0 => ?_) (fun j v0 v1 => ?_) (fun j v0 v1 v2 => ?_) (fun j => ?_)
    · rcases load_site_pc j with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact .inr (.inl ⟨Nat.lt_trans (by decide) h177.1, h177.2⟩)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact .inr (.inl ⟨Nat.lt_trans (by decide) h177.1, h177.2⟩)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact .inr (.inl ⟨Nat.lt_trans (by decide) h177.1, h177.2⟩)
    · exact .inr (.inl (mxLoad_site_pc j))
  · refine wr_site_ind (sounds hpre) hX he hσ rfl
      (P := fun t => t.pc ≤ 1400 ∨ (2105 < t.pc ∧ t.pc ≤ 3112) ∨ 3113 < t.pc)
      (fun j => ?_) (fun j row => ?_)
    · rcases store_site_pc j with h | h | h <;> omega
    · have := stWr_site_pc j row
      omega
  · exact (no_rmw hX he).elim

/-! ### The hypotheses of the read-back -/

/-- **`hrow`: an access with six `bar.sync 0` before it that covers a byte of `state_acc` is
an access of a whole row** (16 bytes at a multiple of 16 from `shared_mem`): it is an access
of the compute loop (`ComputeOwes.acc_row`); the store loop accesses no byte of `state_acc`
(`StoreOwes.acc_free`) and the load loop makes no access. -/
theorem acc_row6 (SO : StoreOwes P L X) (CO : ComputeOwes P L X) {h i c : Nat} {a : Acc}
    {w : Bool} {l : Loc} (hacc : X.Access (h, i) a w) (hcov : a.Covers l)
    (hl : InStateAcc L c l) (h6 : bar0Before X (h, i) = 6) :
    a.size = 16 ∧ ∃ r, a.loc.addr = L.sharedBase + 16 * r := by
  obtain ⟨e, he, hne⟩ : ∃ e, X.get (h, i) = some e ∧ ∀ f, e.kind ≠ .ub f := by
    rcases hacc with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
    · exact ⟨_, he, fun f hf => by cases hf⟩
    · exact ⟨_, he, fun f hf => by cases hf⟩
    · exact ⟨_, he, fun f hf => by cases hf⟩
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he hne
  obtain ⟨b1, b2, b3, b4, -, b6⟩ := stage_bars hst hub
  rcases access_pc hpre hX hacc hσ with h1 | ⟨h1, h2⟩ | h1
  · exfalso
    rcases hst.pc_cases with c1 | c1 | c1 | ⟨-, c1⟩ | ⟨-, c1⟩ | ⟨-, c1⟩ | c1
    · have := b1 c1
      omega
    · rcases Nat.lt_or_ge s.site.pc 621 with h' | h'
      · have := b2 c1.1 (by omega)
        omega
      · have := b3 (by omega)
        omega
    · have := b4 (by omega) (by omega)
      omega
    · omega
    · omega
    · omega
    · omega
  · rcases Nat.lt_or_ge 2944 s.site.pc with h3 | h3
    · exfalso
      obtain ⟨-, j0, s0, -, -, -, hI, -⟩ := hst.of_pc_store h3 h2
      exact SO.acc_free h i s a w l c hg hσ (hI hub) hacc hcov hl
    · obtain ⟨-, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute h1 h3
      exact CO.acc_row h j0 i s a w l c hg hσ hI hacc hcov hl
  · have := b6 h1
    omega

/-- **`hconv`: a write with three `bar.sync 0` before it is a 2-byte write** (a conversion
store). -/
theorem conv_size {h i : Nat} {a : Acc} (hacc : X.Access (h, i) a true)
    (h3 : bar0Before X (h, i) = 3) : a.size = 2 := by
  rcases hacc with ⟨bs, -, hw⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
  · cases hw
  · have hg := Frame.lt_of_get hX he
    obtain ⟨s, j0, s0, hσ, -, -, hI⟩ := conv_of_wr3 hpre hX he h3
    obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
    obtain ⟨j, u, -, rfl⟩ := hev.wr
    rfl
  · exact (no_rmw hX he).elim

/-- **`honce`: a thread writes a byte at most once in the conversion loop**: two of its writes
with three `bar.sync 0` before them that cover one byte are stores of one element, and the
position of a conversion store in the thread's trace is fixed by the element. -/
theorem conv_once {h i i' : Nat} {a1 a2 : Acc} {l : Loc} (h1 : X.Access (h, i) a1 true)
    (h2 : X.Access (h, i') a2 true) (hc1 : a1.Covers l) (hc2 : a2.Covers l)
    (b1 : bar0Before X (h, i) = 3) (b2 : bar0Before X (h, i') = 3) : i = i' := by
  have wr : ∀ {i : Nat} {a : Acc}, X.Access (h, i) a true →
      ∃ pc bs, X.get (h, i) = some ⟨pc, .wr a bs⟩ := by
    intro i a hacc
    rcases hacc with ⟨bs, -, hw⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
    · cases hw
    · exact ⟨pc, bs, he⟩
    · exact (no_rmw hX he).elim
  obtain ⟨pc1, bs1, he1⟩ := wr h1
  obtain ⟨pc2, bs2, he2⟩ := wr h2
  have hg := Frame.lt_of_get hX he1
  obtain ⟨s, j0, s0, hσ, past, -, hI⟩ := conv_of_wr3 hpre hX he1 b1
  obtain ⟨s', j0', s0', hσ', past', -, hI'⟩ := conv_of_wr3 hpre hX he2 b2
  obtain rfl := startupDone_unique past past'
  obtain ⟨pos, hr, -, hd, hev⟩ := Conversion.event_at hpre hX hg he1 hσ hI
  obtain ⟨pos', hr', -, hd', hev'⟩ := Conversion.event_at hpre hX hg he2 hσ' hI'
  obtain ⟨j, u, rfl, rfl⟩ := hev.wr
  obtain ⟨j', u', rfl, rfl⟩ := hev'.wr
  obtain ⟨-, -, o1⟩ := Conversion.slotOf_owner
    (Conversion.elemIx_lt j.isLt (Conversion.st_round hr.pos))
  obtain ⟨-, -, o2⟩ := Conversion.slotOf_owner
    (Conversion.elemIx_lt j'.isLt (Conversion.st_round hr'.pos))
  obtain ⟨-, -, c3, c4⟩ := hc1
  obtain ⟨-, -, d3, d4⟩ := hc2
  simp only [Conversion.wrAddr] at c3 c4 d3 d4
  have hslot : Conversion.slotOf h (Conversion.elemIx j.val u) =
      Conversion.slotOf h (Conversion.elemIx j'.val u') := by omega
  have hix := congrArg Conversion.convOrd hslot
  rw [o1, o2] at hix
  simp only [Conversion.done] at hd hd'
  omega

/-- **`hcover`: every byte of `state_acc` of a block has a write with three `bar.sync 0`
before it, once a thread of the block has made six.** The owner of the byte's element is a
thread of the block; it has made its sixth `bar.sync 0` (`BarFacts.peer_bar0`: the barrier
releases when every thread of the block has arrived), so it has left the Conversion phase, and
a thread that left it has converted all its elements (`Conversion.conv_cover`). -/
theorem acc_cover (hB : BarFacts L X (ctaTiles P)) {k : Nat} (hk : k < (X.tr g).length)
    (hbar : 6 ≤ bar0Before X (g, k)) {l : Loc} (hl : InStateAcc L (g / L.block) l) :
    ∃ h i pcw aw bw, X.get (h, i) = some ⟨pcw, .wr aw bw⟩ ∧ aw.Covers l ∧
      bar0Before X (h, i) = 3 := by
  have hb := hpre.block
  have hg : g < L.threads := by
    by_contra hn
    rw [hX.outside g (by omega)] at hk
    exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨l1, l2, l3, l4⟩ := hl
  -- the element of the byte and its owner
  obtain ⟨el, hel⟩ : ∃ el, el = (l.addr - L.sharedBase) / 2 := ⟨_, rfl⟩
  have hel16 : el < 16384 := by omega
  have ht : Conversion.convOwner el < 192 := by
    unfold Conversion.convOwner
    omega
  obtain ⟨h, hhdef⟩ : ∃ h, h = Protocol.thr L (g / L.block) (Conversion.convOwner el) :=
    ⟨_, rfl⟩
  have hh : h < L.threads := by
    rw [hhdef]
    exact Protocol.thr_lt hb (Protocol.cta_lt hb hg) ht
  have hdiv : h / L.block = g / L.block := by
    rw [hhdef]
    exact Protocol.thr_div hb ht
  have htid : tid h = Conversion.convOwner el := by
    rw [← block_mod hpre, hhdef]
    exact Protocol.thr_mod hb ht
  -- the owner's sixth `bar.sync 0`: it has left the Conversion phase
  obtain ⟨e, pc, md, he, hbe⟩ := hB.peer_bar0 hX hb hh hdiv hk (q := 5) (by omega)
  have helt : e < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f hf => by cases hf)
  obtain ⟨j1, s1, hdone, hj1⟩ := convDone_of_bar5 hst hub hbe
  obtain ⟨j0, s0, hsd, hlen, -⟩ := hdone.entry
  have hleft : Conversion.Left P X h L j0 e :=
    ⟨by omega, s1, by rw [← hlen]; exact hdone.state, by rw [← hlen]; exact hdone.out⟩
  -- its store of the element
  obtain ⟨hi, hslot⟩ := Conversion.slot_cover hel16 htid
  obtain ⟨-, pcw, bw, hw⟩ :=
    Conversion.conv_cover hpre hX hh hsd.state hsd.conversion_in hleft helt hi
  rw [hslot] at hw
  refine ⟨h, _, pcw, _, bw, hw, ⟨l1, ?_, ?_, ?_⟩, ?_⟩
  · show l.cta = cta h
    rw [← block_div hpre, hdiv]
    exact l2
  · show Conversion.wrAddr P el ≤ l.addr
    have := hpre.sharedBase
    unfold Conversion.wrAddr
    omega
  · show l.addr < Conversion.wrAddr P el + 2
    have := hpre.sharedBase
    unfold Conversion.wrAddr
    omega
  · have hwlt : j0 + (2 + 2 * Conversion.convOrd el) < (X.tr h).length :=
      (List.getElem?_eq_some_iff.mp hw).1
    obtain ⟨d, hσw⟩ := followed_event hpre hX hw (by rintro pc' f hf; cases hf)
    rcases Conversion.conversion_inv hpre hX hh hsd.state hsd.conversion_in
      (Nat.le_add_right _ _) hwlt hσw with hI | ⟨hle, -⟩
    · exact (Conversion.conv_store hpre hX hh hsd.state hsd.conversion_in hσw hI hw).1
    · exfalso
      simp only [Conversion.len] at hle
      omega

end

end ValuesEnds

open ValuesEnds

/-- **The field `acc` of `Values.ReadBack`**: a 16-byte read by a compute thread of a row of
the bfloat16 state copy `state_acc` of its block returns the bytes of the thread's own last
16-byte write of that row, or, when it has made no 16-byte write of the row yet (the first
tile), the bytes the conversion loop left there: the bfloat16 payloads of the initial state.

Remaining hypotheses: the protocol contracts `F`, `U`, `C` (assembly groups A, B, C1); the two
hypotheses of the sources, `StateIssues` and `WriteFrame` (group D); and what the Store and the
Compute phase still owe (`StoreOwes.acc_free`, `ComputeOwes.acc_row`). -/
theorem ValuesEnds.readBack_acc_of (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O) (C : StoreCover L X O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) (SO : StoreOwes P L X)
    (CO : ComputeOwes P L X) :
    ∀ g k pc a bs o, g % L.block < 128 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, P.sharedBase + o⟩ → a.size = 16 → o + 16 ≤ 32768 →
      (∃ k' < k, ∃ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ ∧ a'.loc = a.loc ∧
          a'.size = 16 ∧ bs = bs'.map some ∧
          ∀ k'', k' < k'' → k'' < k → ∀ pc'' a'' bs'',
            X.get (g, k'') = some ⟨pc'', .wr a'' bs''⟩ → a''.size = 16 → a''.loc ≠ a.loc) ∨
        ((∀ k' < k, ∀ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ → a'.size = 16 →
            a'.loc ≠ a.loc) ∧
          bs = (List.range 16).map fun i =>
            Values.accInitByte P (Values.seqOf P L g) (Values.headOf P L g) (o + i)) := by
  intro g k pc a bs o _ hrd hloc hsz ho
  have hg := Frame.lt_of_get hX hrd
  have hb := hpre.block
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hrd).1
  have hloc' : a.loc = ⟨.shared, g / L.block, L.sharedBase + o⟩ := by
    rw [hloc, hpre.sharedBase]
  have hacc : X.Access (g, k) a false := .inl ⟨bs, ⟨pc, hrd⟩, rfl⟩
  have hcov0 : a.Covers a.loc := ⟨rfl, rfl, Nat.le_refl _, by omega⟩
  have hin0 : InStateAcc L (g / L.block) a.loc := by
    rw [hloc']
    exact ⟨rfl, rfl, by simp only; omega, by simp only; omega⟩
  -- six `bar.sync 0` before the read: with three, a read is of eight or of four bytes
  have hbar : bar0Before X (g, k) = 6 := by
    rcases (F.stateAcc.phase hacc hcov0 hin0).2.2 with h3 | h6
    · exfalso
      obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX hrd (fun f hf => by cases hf)
      rcases stage_bar3 hst hub h3 with hI | ⟨j0, s0, -, -, hI⟩
      · rcases Startup.read_startup hpre hX hg hrd hσ with ⟨i, -, ha, -⟩ | hleft
        · rw [ha] at hsz
          have h8 : (8 : Nat) = 16 := hsz
          omega
        · exact hI.inv.not_left hleft
      · obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg hrd hσ hI
        obtain ⟨j, u, -, -, ha⟩ := hev.rd
        rw [ha] at hsz
        have h4 : (4 : Nat) = 16 := hsz
        omega
    · exact h6
  exact F.stateAcc.acc_read F.bars hX hb (F.syncGuarded hpre hX) (c := g / L.block)
    (fun o' => Values.accInitByte P (g / L.block % P.sequences) (g / L.block / P.sequences) o')
    hrd hsz hloc' ho hbar
    (fun hacc' hcov' hl' h6 => acc_row6 hpre hX SO CO hacc' hcov' hl' h6)
    (fun hacc' _ _ h3 => conv_size hpre hX hacc' h3)
    (fun h1 h2 c1 c2 _ b1 b2 => conv_once hpre hX h1 h2 c1 c2 b1 b2)
    (fun l hl => acc_cover hpre hX F.bars hklt (by omega) hl)
    (fun hw hc hl h3 => Values.Ends.acc_content (ValuesEnds.followed hpre hX)
      (convRef hpre hX) (earlyRead hpre hX F U hSI hW)
      (by have h1 := hpre.sharedBase; have h2 := hpre.sharedAlignment; omega) hw hc hl h3)
    (fun e pc a bs he => write_length hX C he) (fun _ _ _ _ _ => no_rmw hX)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# No thread makes an undefined-behaviour event

The three fields `computeNoUb`, `loadNoUb`, `storeNoUb` of `DirectFacts` (`Proof/Top/Wire.lean`)
say that no event of a thread is undefined behaviour (an event `⟨pc, .ub f⟩`). They are proved
here for every consistent execution under the precondition, from the data half `DataHalf`
(`DirectData.lean`; `Values.lean: dataHalf` proves it from the value layers).

**Words.** A *followed state* of thread `g` at position `k` is the state of its machine before
its `k`-th event (`At (code L) X g k s`). The machine's *successor* along the event `e` is
`Thread.next L g s e`: `some (some s')` (a state), `none` (*dead*: an instruction between two
events faulted, or the event was the thread's `ret`) or `some none` (the machine *gives up*,
which never happens: `Assembly.tracked`). A *stage* is one of the seven phases of a thread's
run with that phase's invariant at the state (`Assembly.Stage`).

**The induction.** It is the chain's `Assembly.followed` (`Tracked.lean`): every position of a
launched thread up to the end of its trace has a followed state, given `Alive L X` ("no event
other than a `ret` leads from a followed state to a dead one"). So two things are proved per
stage, each from the phase's control half and the data half of the sites of that phase:

* `alive` (`Alive L X`): the successor is not dead. The chain's `alive_of` leaves the four
  phases with a data condition: `conversion_alive` (`Conversion.conversion_ok`; at a load the
  successor is `DataHalf.convLoad`, at a store the condition is `DataHalf.convStore` read
  through the event's closed form), `carryLoad_alive` (`CarryLoad.carry_ok` with
  `DataHalf.carryLoad`), `compute_alive` (`Compute.ok_control` at the seven control positions,
  `DataHalf.tileNext` at the 262 positions of the data path), `store_alive`
  (`Store.store_good`: only an element read can lead to a dead state, `DataHalf.elemRead`).
* `noUb_at`: the event at a followed state is not undefined behaviour. Startup:
  `Startup.noUb_startup`; Conversion: `Conversion.ub_conversion` and `DataHalf.convStore`;
  CarryLoad: `CarryLoad.carry_noUb`; Compute: the closed form `Compute.EvAt` and
  `DataHalf.matrixEv`; Producer: `Producer.ev_not_ub`; Store: the exact event `Store.EvX` and
  `DataHalf.elemStore`; epilogue: `Epilogue.epilogue_ok` and `DataHalf.finalStore`.

`noUb` joins the two: an event at position `k` has no `ret` before it (`Execution.exit_last`),
so its position has a followed state. `everFollowed` is the statement about states for the
other layers: every position that an event follows has a followed state.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Sites of the tile loop -/

/-- The kinds of site of the data path of the tile loop. -/
@[expose]
def isBody : Compute.SK → Bool
  | .ld _ | .ldMx _ | .mma _ | .mv _ | .st _ | .stWr _ => true
  | .load j => decide (159 ≤ j.val) && decide (j.val ≤ 176)
  | _ => false

/-- Every position of a tile between the two polls and the named barrier is on the data
path. -/
theorem body_pos : ∀ n < 268, 2 ≤ n → n < 264 → isBody (Compute.skOf n) = true := by
  decide +kernel

/-- A site of a kind of the data path is a site of `TileSite`. -/
theorem tileSite_of {k : Compute.SK} {s : Site} (hat : k.At s) (hb : isBody k = true) :
    TileSite s := by
  cases k <;> simp only [isBody, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  all_goals simp only [Compute.SK.At] at hat
  · subst hat; exact trivial
  · obtain ⟨row, rfl⟩ := hat; exact trivial
  · subst hat; exact trivial
  · subst hat; exact trivial
  · subst hat; exact trivial
  · obtain ⟨row, rfl⟩ := hat; exact trivial
  · subst hat; exact hb

/-- A site of the kind of a warp matrix event is a site of `MatrixSite`. -/
theorem matrixSite_of {k : Compute.SK} {s : Site} (hat : k.At s)
    (hm : Compute.Proto.isMx k = true) : MatrixSite s := by
  cases k <;> simp only [Compute.Proto.isMx, Bool.false_eq_true] at hm
  all_goals simp only [Compute.SK.At] at hat
  · obtain ⟨row, rfl⟩ := hat; exact trivial
  · subst hat; exact trivial
  · subst hat; exact trivial
  · subst hat; exact trivial

/-! ### The successor of a followed state -/

/-- The state before position `k + 1` is the machine's successor along the event at `k`. -/
theorem stateAt_next {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) :
    Frame.stateAt (code L) X g (k + 1) = Thread.next L g s e := by
  rw [Frame.stateAt_succ he, hσ]
  rfl

/-- A followed successor is not dead. -/
theorem alive_of_followed {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s)
    (h : ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    Thread.next L g s e ≠ none := by
  obtain ⟨s', hs'⟩ := h
  rw [stateAt_next he hσ] at hs'
  rw [hs']
  exact fun h => by cases h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hD : DataHalf P L mem0 X) (hg : g < L.threads)
include hpre hX hD hg

/-! ### No thread dies -/

/-- **Conversion phase**: the successor of an event at a state of the invariant is not
dead. -/
theorem conversion_alive {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Conversion.Inv P X g j0 k s) :
    Thread.next L g s e ≠ none := by
  obtain ⟨pos, hr, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
  have hok : Conversion.DataOk s e → Thread.next L g s e ≠ none := fun hdata => by
    obtain ⟨-, s', hn⟩ := Conversion.conversion_ok hpre hX hg he hσ hI hdata
    rw [hn]
    exact fun h => by cases h
  cases pos with
  | ld j u => exact alive_of_followed he hσ (hD.convLoad g k s e j hg hσ hr.site he)
  | st j u =>
    have hub := hD.convStore g k s e j hg hσ hr.site he
    refine hok ⟨fun a bs hk => ?_, fun j' hs => ?_⟩
    · rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩ <;> cases hk
    · have h := hr.site.symm.trans hs
      simp only [Conversion.Pos.site, Site.store.injEq, Fin.mk.injEq] at h
      obtain rfl : j = j' := Fin.ext h
      rcases hev with ⟨v', hv, -⟩ | ⟨f, -, rfl⟩
      · exact ⟨v', hv⟩
      · exact absurd rfl (hub _ f)
  | fence =>
    refine hok ⟨fun a bs hk => ?_, fun j' hs => ?_⟩
    · rw [show e = _ from hev] at hk
      cases hk
    · have h := hr.site.symm.trans hs
      simp [Conversion.Pos.site] at h
  | bar j =>
    refine hok ⟨fun a bs hk => ?_, fun j' hs => ?_⟩
    · rw [show e = _ from hev] at hk
      cases hk
    · have h := hr.site.symm.trans hs
      simp [Conversion.Pos.site] at h

/-- **CarryLoad phase**: the successor of an event at a state of the invariant is not dead. -/
theorem carryLoad_alive {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : CarryLoad.Inv P X g j0 k s) :
    Thread.next L g s e ≠ none := by
  have hdata : CarryLoad.DataOk e := by
    intro a bs hk
    obtain ⟨pos, hr, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
    cases pos with
    | ld j =>
      obtain ⟨bs', -, rfl⟩ := hev
      obtain rfl : bs' = bs := by
        simp only [Kind.rd.injEq] at hk
        exact hk.2
      have hs : s.site = .load ⟨31 + j.val, by omega⟩ := by
        rw [hr.site]
        simp only [CarryLoad.Pos.site, CarryLoad.ldSite, j.isLt, ↓reduceDIte]
      exact hD.carryLoad g k s j _ _ _ hg (by rw [block_mod hpre]; exact hr.pos.1) hσ hs he
    | fence =>
      rw [show e = _ from hev] at hk
      cases hk
  obtain ⟨-, s', hn⟩ := CarryLoad.carry_ok hpre hX hg he hσ hI hdata
  rw [hn]
  exact fun h => by cases h

/-- **Compute phase**: the successor of an event at a state of the invariant is not dead. -/
theorem compute_alive {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Compute.Inv P L X g j0 k s) :
    Thread.next L g s e ≠ none := by
  obtain ⟨pos, hR, -⟩ := hI
  have hctl : pos.control → Thread.next L g s e ≠ none := fun hctl => by
    obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    obtain ⟨s', hn⟩ := Compute.ok_control hpre hg hR hctl hat hc hf
    rw [hn]
    exact fun h => by cases h
  cases pos with
  | entry => exact hctl trivial
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    by_cases hb : 2 ≤ n ∧ n < 264
    · have hts : TileSite s.site := tileSite_of hR.site (body_pos n hn hb.1 hb.2)
      have hc : g % L.block < 128 := by
        rw [block_mod hpre]
        exact Compute.Proto.refAt_compute hR
      exact alive_of_followed he hσ (hD.tileNext g k s e hg hc hσ hts he)
    · exact hctl (show n ≤ 1 ∨ 264 ≤ n by omega)

/-- **Store phase**: the successor of an event at a state of the invariant is not dead. -/
theorem store_alive {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Store.Inv P X g k s) : Thread.next L g s e ≠ none := by
  obtain ⟨pos, hr, -, -, ⟨d', hd⟩ | ⟨hrd, hn⟩⟩ := Store.store_good hpre hX hg he hσ hI
  · rw [hd]
    exact fun h => by cases h
  · have hs : ElemReadSite s.site := by
      rw [hr.site]
      cases pos <;> first | exact hrd.elim | exact trivial | rfl
    exact alive_of_followed he hσ (hD.elemRead g k s e hg hσ hs he)

omit hg in
/-- **No thread dies**: no event of a launched thread other than its `ret` leads from a
followed state to a dead state. -/
theorem alive : Alive L X :=
  alive_of hpre hX fun g k s e hg he hσ h => by
    rcases h with ⟨j0, hI⟩ | ⟨j0, hI⟩ | ⟨-, j0, hI⟩ | ⟨-, hI⟩
    · exact conversion_alive hpre hX hD hg he hσ hI
    · exact carryLoad_alive hpre hX hD hg he hσ hI
    · exact compute_alive hpre hX hD hg he hσ hI
    · exact store_alive hpre hX hD hg he hσ hI

/-! ### The event at a followed state is not undefined behaviour -/

/-- **Compute phase**: the event at a state of the invariant is not undefined behaviour. -/
theorem compute_noUb {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Compute.Inv P L X g j0 k s) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨pos, hR, -⟩ := hI
  have hev := Compute.Proto.ev_at hpre hX hR hσ he
  rintro pc f rfl
  cases pos with
  | entry => cases (show (⟨pc, .ub f⟩ : Event) = _ from hev)
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    rcases Compute.Proto.pos_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h264⟩
    · obtain ⟨ok, h⟩ := Compute.Proto.evAt_0.mp hev
      cases h
    · obtain ⟨ok, h⟩ := Compute.Proto.evAt_1.mp hev
      cases h
    · cases Compute.Proto.evAt_264.mp hev
    · cases Compute.Proto.evAt_265.mp hev
    · cases Compute.Proto.evAt_266.mp hev
    · cases Compute.Proto.evAt_267.mp hev
    · rw [Compute.Proto.evAt_body h2 h264] at hev
      by_cases ha : (Compute.Proto.addrOf n).2.2 = 0
      · have hm : MatrixSite s.site := matrixSite_of hR.site (Compute.Proto.mx_pos n hn h2 h264 ha)
        exact hD.matrixEv g k s _ hg (by rw [block_mod hpre]; exact Compute.Proto.refAt_compute hR)
          hσ hm he pc f rfl
      · rw [ite_eq_right ha] at hev
        rcases hev with ⟨bs, h, -⟩ | ⟨bs, h, -⟩ <;> cases h

/-- **The event at a followed state is not undefined behaviour.** -/
theorem noUb_at {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  obtain ⟨hst, hub⟩ := stage_event hpre hX hg he hσ
  cases hst with
  | startup hI =>
    rintro pc f rfl
    exact hI.inv.not_left (Startup.noUb_startup hpre hX hg he hσ)
  | conversion _ _ hI =>
    rintro pc f rfl
    obtain ⟨j, hs, -⟩ := Conversion.ub_conversion hpre hX hg he hσ hI
    exact hD.convStore g k s _ j hg hσ hs he pc f rfl
  | carryLoad _ _ hI => exact CarryLoad.carry_noUb hpre hX hg he hσ hI
  | compute _ _ _ _ hI => exact compute_noUb hpre hX hD hg he hσ hI
  | producer hr _ _ _ hI =>
    obtain ⟨pos, w, p, x, rfl, -, -, hev, -⟩ := Producer.producer_good hpre hX hg hr he hσ hI
    exact Producer.ev_not_ub hev
  | store hr _ _ _ hI _ =>
    obtain ⟨pos, hr', -, hev, -⟩ := Store.store_good hpre hX hg he hσ (hI hub)
    cases pos with
    | gst t row c j =>
      rcases hev with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
      · exact fun pc f h => by cases h
      · exact hD.elemStore g k s _ j hg hσ hr'.site he
    | _ => exact Store.EvX.noUb hev (fun _ _ _ _ h => by cases h)
  | epilogue _ _ _ hI =>
    refine (Epilogue.epilogue_ok hpre hX hg he hσ (hI hub) fun j hs => ?_).1
    obtain ⟨pos, hr', hon, -, -, -, hex⟩ := Epilogue.event_at hpre hX hg he hσ (hI hub)
    have h := hr'.site.symm.trans hs
    cases pos with
    | st j' =>
      simp only [Epilogue.Pos.site, Site.store.injEq, Fin.mk.injEq] at h
      obtain rfl : j' = j := Fin.ext (by omega)
      rcases hex with ⟨v, hv, -⟩ | ⟨f, -, rfl⟩
      · exact ⟨v, hv⟩
      · exact absurd rfl
          (hD.finalStore g k s _ j' hg (by rw [block_mod hpre]; exact hon) hσ hr'.site he _ f)
    | _ => simp [Epilogue.Pos.site] at h

omit hg in
/-- **Every position that an event follows has a followed state.** -/
theorem everFollowed {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ∃ s, At (code L) X g k s := by
  have hg := Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  refine followed hpre hX (alive hpre hX hD) hg (Nat.le_of_lt hk) fun i pc hi hx => ?_
  have := Execution.exit_last hX hg hx
  omega

omit hg in
/-- **No thread makes an undefined-behaviour event.** -/
theorem noUb (g k pc : Nat) (f : Fault) : X.get (g, k) ≠ some ⟨pc, .ub f⟩ := by
  intro he
  obtain ⟨s, hσ⟩ := everFollowed hpre hX hD he
  exact noUb_at hpre hX hD (Frame.lt_of_get hX he) he hσ pc f rfl

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.Direct

end

public section

/-!
# The direct safety facts and the sources of the tensor loads, for every consistent execution

This file assembles the fourteen fields of `Top.DirectFacts P L mem0 X` (`Proof/Top/Wire.lean`)
and the progress premise `TensorSources L mem0 X` (`Lemmas/Hw/Step/TensorDrain.lean`) from the
per-phase theorems of the reference layer (`Proof/Ref`), by the case principle of the chain
(`Assembly.Stage`: every followed state of a thread is in one of seven phases, with that
phase's invariant).

    theorem direct (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
        (hD : DataHalf P L mem0 X) : Top.DirectFacts P L mem0 X
    theorem tensorSources (hpre : Pre P L mem0)
        (hmax : Maximal L kernel Assumptions.all mem0 X) : TensorSources L mem0 X

**Where each field comes from.**

| field | theorem | from |
|---|---|---|
| `computeNoUb`, `loadNoUb`, `storeNoUb` | `Direct.noUb` (`DirectNoUb.lean`) | `DataHalf` |
| `memSpaces`, `sharedFrame` | `Direct.memSpaces`, `Direct.sharedFrame` | `intent_class` |
| `globalReadFrame` | `Direct.globalReadFrame` | `intent_class` |
| `writeFrame` | `Direct.writeFrame` | `intent_class`, `GWrite.frame` |
| `globalWriteOnce` | `Direct.globalWriteOnce` | `intent_class`, `GWrite.unique` |
| `matrixShape` | `Direct.matrixShape` | `matrix_event` |
| `matrixCount` | `Direct.matrixCount` | `matrix_event`, `Epilogue.matrix_exit` |
| `mmaOperands` | field of `DataHalf` | the value layer |
| `loadFill`, `loadBounds` | `Source.loads_fill`, `Source.loads_bounds` | `Direct.loadShapes` |
| `storeBounds` | `Direct.storeBounds` | `memEv` |

Only the three no-undefined-behaviour fields and `mmaOperands` use the data half
`DataHalf` (`DirectData.lean`: what the value layers owe); the ten other fields and
`tensorSources` are proved from the precondition and consistency alone. Nothing else is
assumed: no phase owes anything to this file.

`Direct.tensorSources` is the statement for every consistent execution (a maximal execution is
consistent).

**Words.** `intent_class` (`DirectFoot.lean`) puts every memory operation of the execution
into one of three classes: in the window of the issuing thread's block, a read of launch
input bytes, or a global write (`GWrite`). `memEv` (`DirectMem.lean`) classifies the events.
A *matrix event* is the warp-level event of one of the 182 matrix instructions of the tile
loop; `matrix_event` says that it is made by a compute thread at a state of the Compute phase,
at the instruction that the count of the thread's earlier matrix events names, and that the
count stays below 182 per tile of the thread's sequence.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls kindCls)

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace Direct

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-! ### Memory: spaces, frames, the uniqueness of global writes -/

/-- **`DirectFacts.memSpaces`**: every memory operation is on shared or on global memory. -/
theorem memSpaces : ∀ e a, X.MemTouches e a →
    a.loc.space = .shared ∨ a.loc.space = .global := by
  rintro r a (⟨w, hi⟩ | ⟨i, bs, -, hnc⟩)
  · rcases intent_class hpre hX hi with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h.1
    · exact .inr h
    · exact .inr (h.global hpre hX)
  · exact (no_nc hpre hX hnc).elim

/-- **`DirectFacts.sharedFrame`**: every access of shared memory is in the data part of the
window of the issuing thread's own block. -/
theorem sharedFrame : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
    a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  rintro r a (⟨w, hi⟩ | ⟨i, bs, -, hnc⟩) hs
  · rcases intent_class hpre hX hi with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · rw [h] at hs
      cases hs
    · rw [h.global hpre hX] at hs
      cases hs
  · exact (no_nc hpre hX hnc).elim

/-- **`DirectFacts.globalReadFrame`**: a byte of global memory that is read is a launch input
byte. -/
theorem globalReadFrame : ∀ e a l, X.MemTouches e a → ¬ X.Intent e a true → a.Covers l →
    l.space = .global → mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l := by
  rintro r a l (⟨w, hi⟩ | ⟨i, bs, -, hnc⟩) hnw hc hgl
  · rcases intent_class hpre hX hi with h | ⟨-, -, h⟩ | ⟨rfl, -⟩
    · rw [covers_space hc, h.1] at hgl
      cases hgl
    · exact h l hc
    · exact absurd hi hnw
  · exact (no_nc hpre hX hnc).elim

/-- A write intent that covers a global byte is a global write of the kernel. -/
theorem gwrite_of {r : AsyncCopy.Ref} {a : Acc} {l : Loc} (hi : X.Intent r a true)
    (hc : a.Covers l) (hgl : l.space = .global) : GWrite P L X r a := by
  rcases intent_class hpre hX hi with h | ⟨-, h, -⟩ | ⟨-, h⟩
  · rw [covers_space hc, h.1] at hgl
    cases hgl
  · cases h
  · exact h

/-- **`DirectFacts.writeFrame`**: every byte of global memory that some operation writes is an
output byte of a token of the batch or a byte of the final state. -/
theorem writeFrame : ∀ w a l, X.Intent w a true → a.Covers l → l.space = .global →
    P.OutputByte l ∨ P.StateByte l :=
  fun r a l hi hc hgl => (gwrite_of hpre hX hi hc hgl).frame hpre hX hc

/-- **`DirectFacts.globalWriteOnce`**: two write intents that cover one global byte are one
operation. -/
theorem globalWriteOnce : ∀ e f a b l, X.Intent e a true → X.Intent f b true → a.Covers l →
    b.Covers l → l.space = .global → e = f :=
  fun e f a b l hi hi' hc hc' hgl =>
    (gwrite_of hpre hX hi hc hgl).unique hpre hX (gwrite_of hpre hX hi' hc' hgl) hc hc'

/-! ### Tensor copies -/

/-- **Every tensor load of the execution is a load of the initial state or of a tile**: the
hypothesis `LoadShapes` of the source side of the loads (`Ref/Source/Sources.lean`). -/
theorem loadShapes : Source.LoadShapes P L X := by
  rintro ⟨g, k⟩ al sp ⟨pc, he⟩
  have hm := memEv hpre hX he (fun f h => by cases h)
  cases hm with
  | quiet h => exact absurd rfl (h.2.2.1 al sp)
  | load hsh _ _ => exact hsh

/-- **`DirectFacts.storeBounds`**: no tensor store selects an out-of-bounds element. -/
theorem storeBounds : ∀ i address s, X.TensorStoreIssue i address s →
    ¬ TensorHasOob s.descriptor s.origin s.rows := by
  rintro ⟨g, k⟩ al sp ⟨pc, he⟩
  have hg := Frame.lt_of_get hX he
  have hm := memEv hpre hX he (fun f h => by cases h)
  cases hm with
  | quiet h => exact absurd rfl (h.2.2.2 al sp)
  | tile hσ hI =>
    obtain ⟨t, i, rfl, hfull, -⟩ := tile_at hpre hX hg he hσ hI
    have hi := i.isLt
    have htok := Store.tok_le hpre g
    exact storeOut_noOob (by omega) (by omega) (headOf_lt hpre hg)
  | final hE hj => exact Epilogue.ts_bounds hpre hX hg hE hj he

/-! ### The matrix schedule -/

omit hX in
/-- The total of matrix events of a compute thread: 182 per tile of its sequence. -/
theorem matrixTotal_compute (hc : tid g < 128) :
    Top.matrixTotal P L g = 182 * Compute.tilesOf P g := by
  have hb : g % 192 < 128 := hc
  simp only [Top.matrixTotal, Top.tilesOf, Top.seqOf, Compute.tilesOf, seqOf, hpre.block, hb,
    ↓reduceIte]

omit hX in
/-- A thread that is no compute thread has no matrix event to make. -/
theorem matrixTotal_other (hc : 128 ≤ tid g) : Top.matrixTotal P L g = 0 := by
  have hb : ¬ g % 192 < 128 := by
    unfold tid at hc
    omega
  simp only [Top.matrixTotal, hpre.block, hb, ↓reduceIte]

/-- **A matrix event** is made by a compute thread at a state of the Compute phase: at the
matrix instruction of the code whose number is the count of the thread's earlier matrix events
modulo 182, with that instruction's operation; and with it the thread has made at most 182
matrix events per tile of its sequence. -/
theorem matrix_event {k pc : Nat} {op : MatrixOp} {own recv : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .matrix op own recv⟩) :
    tid g < 128 ∧
      Top.matrixSites[((X.tr g).take k).countP isMatrix % 182]? = some (pc, op) ∧
      ((X.tr g).take k).countP isMatrix + 1 ≤ 182 * Compute.tilesOf P g := by
  obtain ⟨s, hσ, hst, -⟩ := event_stage hpre hX he (fun f h => by cases h)
  -- the site is a matrix site, hence an instruction of the compute loop
  have hcls : siteCls s.site = .matrix :=
    matrix_site_ind (sounds hpre) hX he hσ rfl (P := fun site => siteCls site = .matrix)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hpc : 2105 < s.site.pc ∧ s.site.pc ≤ 2944 :=
    matrix_site_ind (sounds hpre) hX he hσ rfl
      (P := fun site => 2105 < site.pc ∧ site.pc ≤ 2944)
      (fun j _ => (by decide +kernel : ∀ j : Fin 44,
        2105 < (Site.matrixLoad j).pc ∧ (Site.matrixLoad j).pc ≤ 2944) j)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hr, j0, s0, -, -, -, hI⟩ := hst.of_pc_compute hpc.1 hpc.2
  obtain ⟨pos, hR, hled, -⟩ := hI
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hR.site
    rw [hs] at hcls
    cases hcls
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    have hsk : (Compute.skOf n).At s.site := hR.site
    obtain ⟨-, hlt, htab, -⟩ := Compute.mx_tab n hn (by rw [← Compute.cls_at hsk]; exact hcls)
    have hcnt : ((X.tr g).take k).countP isMatrix = 182 * t + Compute.matOf n :=
      congrArg Compute.Led.mats hled
    have ht : t < Compute.tilesOf P g := hR.facts.lt
    refine ⟨hr, ?_, by omega⟩
    rw [hcnt, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    obtain ⟨op', hop'⟩ := Compute.mxPcs_site htab
    obtain ⟨ins', i', hc', hi', rfl⟩ := Compute.matrixSites_op hop'
    rw [← Compute.pc_at hsk] at hc' hop'
    obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hc)
    rw [hi'] at hf
    have hf' : Fires s.site.pc (matrixTmpl L g tt i') ⟨pc, .matrix op own recv⟩ o := hf
    have hop : op = i'.op := Compute.matrix_op hf' rfl
    have hpc' : pc = s.site.pc := Frame.event_pc (sounds hpre) hX he hσ
    rw [hop', hpc', hop]

/-- **`DirectFacts.matrixShape`**: the `n`-th warp matrix event of a thread is at the
`n mod 182`-th matrix instruction of the code and has its operation. -/
theorem matrixShape : ∀ g k pc op own recv, X.get (g, k) = some ⟨pc, .matrix op own recv⟩ →
    Top.matrixSites[((X.tr g).take k).countP isMatrix % 182]? = some (pc, op) :=
  fun g k pc op own recv he => (matrix_event hpre hX he).2.1

omit hpre hX in
/-- An event of the class of the matrix events is a matrix event. -/
theorem matrix_of_isMatrix {e : Event} (h : isMatrix e = true) :
    ∃ pc op own recv, e = ⟨pc, .matrix op own recv⟩ := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first
    | exact ⟨_, _, _, _, rfl⟩
    | cases h

/-- A thread that is no compute thread makes no matrix event. -/
theorem no_matrix (hc : 128 ≤ tid g) (es : List Event) (hsub : ∀ e ∈ es, e ∈ X.tr g) :
    es.countP isMatrix = 0 := by
  rw [List.countP_eq_zero]
  intro e hmem hm
  obtain ⟨k, hk⟩ := List.getElem?_of_mem (hsub e hmem)
  obtain ⟨pc, op, own, recv, rfl⟩ := matrix_of_isMatrix hm
  have := (matrix_event hpre hX (g := g) (k := k) hk).1
  omega

/-- The matrix events among the first `m` events of a thread are at most its total. -/
theorem matrix_le (g : Nat) : ∀ m, m ≤ (X.tr g).length →
    ((X.tr g).take m).countP isMatrix ≤ Top.matrixTotal P L g := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[m]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [Frame.countP_take_succ_ite isMatrix he]
    by_cases hmx : isMatrix e = true
    · obtain ⟨pc, op, own, recv, rfl⟩ := matrix_of_isMatrix hmx
      obtain ⟨hc, -, hle⟩ := matrix_event hpre hX (g := g) (k := m) he
      rw [matrixTotal_compute hpre hc, ite_eq_left hmx]
      exact hle
    · rw [ite_eq_right hmx]
      exact ih (by omega)

/-- **`DirectFacts.matrixCount`**: a thread makes at most `matrixTotal` matrix events, and
exactly that many if it exits. -/
theorem matrixCount : ∀ g, (X.tr g).countP isMatrix ≤ Top.matrixTotal P L g ∧
    ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ →
      (X.tr g).countP isMatrix = Top.matrixTotal P L g := by
  intro g
  refine ⟨?_, fun j pc he => ?_⟩
  · have h := matrix_le hpre hX g (X.tr g).length le_rfl
    rwa [List.take_length] at h
  · have hg := Frame.lt_of_get hX he
    obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
    obtain ⟨-, hpc⟩ := exit_site_pc (sounds hpre) hX he hσ rfl
    obtain ⟨j0, s0, past, hj, -, -⟩ := hst.of_pc_epilogue (by omega) (.inl hub)
    rw [Epilogue.matrix_exit hpre hX hg ⟨s0, past.state, past.into⟩ hj he]
    obtain ⟨j1, s1, -, -, ⟨hr, -, hO, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩⟩ := past.entry
    · rw [matrixTotal_compute hpre hr]
      exact congrArg Compute.Led.mats hO.2.1
    · have hc : 128 ≤ tid g := ((warp_eq4_iff g).mp hr).1
      rw [matrixTotal_other hpre hc]
      exact no_matrix hpre hX hc _ fun e h => List.mem_of_mem_take h
    · have hc : 128 ≤ tid g := by
        unfold warp at hr
        unfold tid
        omega
      rw [matrixTotal_other hpre hc]
      exact no_matrix hpre hX hc _ fun e h => List.mem_of_mem_take h

end

/-- **The sources of the tensor loads are fixed**, for every consistent execution: every
tensor load is routed to its block, has a valid descriptor and a non-empty box, and every
global byte it reads has a launch value that no write of the execution covers. -/
theorem tensorSources (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : TensorSources L mem0 X :=
  Source.tensorSources hpre hX (writeFrame hpre hX) (loadShapes hpre hX)

end Direct

/-! ### The two results -/

/-- **The direct safety facts of a consistent execution**, from the data half that the value
layers owe (`DataHalf`): the absence of undefined-behaviour events, the footprints of all
memory operations, the uniqueness of global writes, the schedule of the matrix instructions and
the operands of the tensor copies. -/
theorem direct (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hD : DataHalf P L mem0 X) : Top.DirectFacts P L mem0 X where
  computeNoUb g k pc f _ := Direct.noUb hpre hX hD g k pc f
  loadNoUb g k pc f _ _ := Direct.noUb hpre hX hD g k pc f
  storeNoUb g k pc f _ := Direct.noUb hpre hX hD g k pc f
  memSpaces := Direct.memSpaces hpre hX
  sharedFrame := Direct.sharedFrame hpre hX
  globalReadFrame := Direct.globalReadFrame hpre hX
  writeFrame := Direct.writeFrame hpre hX
  globalWriteOnce := Direct.globalWriteOnce hpre hX
  matrixShape := Direct.matrixShape hpre hX
  matrixCount := Direct.matrixCount hpre hX
  mmaOperands := hD.mmaOperands
  loadFill := Source.loads_fill (Direct.loadShapes hpre hX)
  loadBounds := Source.loads_bounds hpre hX (Direct.loadShapes hpre hX)
  storeBounds := Direct.storeBounds hpre hX

/-- **The progress premise `TensorSources`** for a maximal execution. -/
theorem tensorSources (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Assumptions.all mem0 X) : TensorSources L mem0 X :=
  Direct.tensorSources hpre hmax.1

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end

end

section

public section

/-!
# The values at the ends of the tile loop, wired to the reference and protocol layers

`Proof/Values/Ends/` proves what the data are in the four stretches of the kernel around the
tile loop (the conversion loop, the carry loads, the final stores, the store path of a partial
last tile), from contracts of the reference layer and of the protocol layer.
`ValuesEndsRef.lean` proves the reference-layer contracts for a whole execution, and
`ValuesEndsAcc.lean` the read-back of the bfloat16 state copy (the field `acc` of
`Values.ReadBack`), both from two structures of facts that the Store and the Compute phase
owed (`StoreOwes`, `ComputeOwes`). `Ref/Store/ValuesOwes.lean` and `ValuesEndsCompute.lean`
prove the two structures. This file discharges them, instantiates the value layer's theorems
with the contracts and states the results in the shapes their consumers ask for. Importing it
gives all of these files.

**Words.** A *followed state* of thread `g` at position `k` is the state `s` of the thread's
machine before the thread's `k`-th event (`Frame.stateAt (code L) X g k = some (some s)`);
"the successor is followed" means that the machine has a state at position `k + 1`. A
*compute thread* has index `g % L.block` below 128 in its thread block; the *store leader* of
a block is its thread 160. *Undefined behaviour* is an event `⟨pc, .ub f⟩`. `O : Owners` are
the four functions of the protocol layer that name the writer of a byte of the buffer region.

## What is here

Helpers are in the namespace `Assembly.ValuesEnds`; the final theorems are in `Assembly`.

* `storeRef`, `storeCtl`: the last two of the five reference-layer contracts (`convRef`,
  `carryRef`, `finalRef` are in `ValuesEndsRef.lean`), with what the two phases owed
  discharged by `Store.storeOwes` (`Ref/Store/ValuesOwes.lean`) and `ValuesEnds.computeOwes`
  (`ValuesEndsCompute.lean`).
* `readBack_acc`: the field `acc` of `Values.ReadBack` (`ValuesEndsAcc.lean`).
* `ValuesEnds.finalSlots`: the value layer's hypothesis `FinalSlots` (which shared byte a slot
  of a final-state tensor store reads), from the epilogue's `final_slots`.
* `ValuesEnds.OutStage`, `ValuesEnds.leaderReads`: the value layer's hypothesis `LeaderReads`
  (what the store leader reads from the output buffers) from the protocol layer's read-back
  `UnionFacts.leader_read` and the field `stage` of `Protocol.OutContent`, which the value
  induction of the tile loop proves.
* `out_final'`, `out_elem'`: the fields `final` and `elem` of `Protocol.OutContent P L X O`,
  in the fields' own shapes.
* The data half of "no undefined-behaviour event", one theorem per field of
  `DataHalf` (`DirectData.lean`) that is about the ends of the tile loop, in the field's exact
  shape: `dataHalf_convLoad`, `dataHalf_convStore`, `dataHalf_carryLoad`,
  `dataHalf_elemRead`, `dataHalf_elemStore`, `dataHalf_finalStore`.

## Hypotheses that remain, and who owes them

Every theorem takes the precondition `hpre : Pre P L mem0` and consistency
`hX : Consistent L kernel Assumptions.all mem0 X`. Besides them:

* `F : Protocol.Facts P L X`, `U : UnionFacts L X (ctaTiles P) O`, `C : StoreCover L X O` (for
  any owner functions `O`): the assembly groups A, B and C1. Used by `readBack_acc`,
  `dataHalf_convLoad`, `dataHalf_convStore`, `dataHalf_carryLoad` and `leaderReads`.
* `Source.StateIssues P L X`, `Source.WriteFrame P X`: the assembly of the direct facts
  (group D). Used by the same theorems, except `leaderReads`.
* `Values.Ends.FinalCarries P L X` (the carries at the first final store hold the state after
  the last token): the value induction of the tile loop. Used by `out_final'` and
  `dataHalf_finalStore`.
* `Values.Ends.LeaderReads P L X`, which `ValuesEnds.leaderReads` gives from `F`, `U`, `C` and
  `ValuesEnds.OutStage P L X O` (the field `stage` of `OutContent`: the value induction of the
  tile loop). Used by `dataHalf_elemRead` and `dataHalf_elemStore`.

`convRef`, `carryRef`, `finalRef`, `storeRef`, `storeCtl`, `out_elem'`, `ValuesEnds.followed`
and `ValuesEnds.finalSlots` need nothing besides `hpre` and `hX`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before storeLeader Facts UnionFacts StoreCover Owners
  ctaTiles noEvents no_rmw blockOf blockOf_lt stageOf outByte outStage OutLast FinalLast Bar)
open PTX.Kernels.FlashKdaFwd.Proof.Values (Followed)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (EarlyRead FinalCarries FinalSlots LeaderReads
  finalSite carrySite elemReg chunkOut)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace ValuesEnds

private theorem computeOwes (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : ComputeOwes P L X where
  wr_shared _ _ _ _ _ _ _ _ hs hI he := Compute.Proto.wr_shared hpre hX hs hI he
  acc_row _ _ _ _ _ _ _ _ _ hs hI hacc hcov hl :=
    Compute.Proto.stateAcc_row hpre hX hs hI hacc hcov hl

/-- The window of a block starts at a multiple of 32 (of 128, in fact). -/
theorem sharedBase_mod (hpre : Pre P L mem0) : L.sharedBase % 32 = 0 := by
  have h1 := hpre.sharedBase
  have h2 := hpre.sharedAlignment
  omega

/-- **The field `stage` of `Protocol.OutContent`**, as a proposition of its own: the owning
compute thread's last write of a byte of a live row of the output buffer in tile `b` carries
the specified byte `Protocol.outStage`. The value induction of the tile loop proves it. -/
@[expose]
def OutStage (P : Params) (L : Launch) (X : Execution) (O : Owners) : Prop :=
  ∀ {s h : Nat}, s < P.sequences → h < P.heads → ∀ b off : Nat, off < 4096 →
    16 * b + off % 256 / 16 < P.length s →
    ∀ (ga : Fin 128) (iw : Nat) (aw : Acc) (bw : List Byte),
      O.out (outByte L (blockOf P s h) (stageOf b).val off) = ga.val →
      OutLast L X (blockOf P s h) (stageOf b) ga (b / 2)
        (outByte L (blockOf P s h) (stageOf b).val off) iw aw bw →
        wbyte aw bw (outByte L (blockOf P s h) (stageOf b).val off) = outStage P s h b off

/-- The field `stage` of `OutContent` is `OutStage`. -/
theorem OutStage.of {O : Owners} (V : Protocol.OutContent P L X O) : OutStage P L X O :=
  V.stage

/-- The tensor stores are at the machine's tensor-copy sites from 226 on: the sixteen of a
full tile at instructions of the store leader's loop, the sixteen of the final state in the
epilogue after its second `bar.sync 0`. -/
theorem ts_site_pc : ∀ j : Fin 258, 226 ≤ j.val →
    (2944 < (Site.tensorCopy j).pc ∧ (Site.tensorCopy j).pc ≤ 3112) ∨
      3775 < (Site.tensorCopy j).pc := by decide +kernel

/-- The four element reads of the vector load are at one instruction of the store leader's
loop. -/
theorem read_site_pc {site : Site} {m : Nat} (h : readIdx site = some m) :
    m < 4 ∧ 2944 < site.pc ∧ site.pc ≤ 3112 := by
  have h177 := load177_pc
  cases site <;> simp only [readIdx, reduceCtorEq, Option.some.injEq] at h
  case load j =>
    split at h
    · rename_i hj
      obtain rfl : j = 177 := Fin.ext hj
      simp only [Option.some.injEq] at h
      exact ⟨by omega, h177⟩
    · cases h
  case loadEl1 j v0 =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨by omega, h177⟩
  case loadEl2 j v0 v1 =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨by omega, h177⟩
  case loadEl3 j v0 v1 v2 =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨by omega, h177⟩

/-- A site of the family `ElemReadSite` (`DirectData.lean`) is an element read with an
index. -/
theorem readIdx_of_site {site : Site} (h : ElemReadSite site) : ∃ m, readIdx site = some m := by
  cases site <;> simp only [ElemReadSite] at h
  case load j => exact ⟨0, by simp only [readIdx, h, ↓reduceIte]⟩
  case loadEl1 j v0 => exact ⟨1, rfl⟩
  case loadEl2 j v0 v1 => exact ⟨2, rfl⟩
  case loadEl3 j v0 v1 v2 => exact ⟨3, rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The shared byte that a slot of a final-state store reads** (`Values.Ends.FinalSlots`):
a tensor store with a slot that writes a byte of the final state is a store of the epilogue
(a store of a full tile writes the output array: the field `ts_out` of `Store.storeOwes`),
and the epilogue's `final_slots` gives the byte. -/
theorem finalSlots : FinalSlots P L X := by
  intro s h b i pc al x y z sp l v k hs hh hb he hw hrl
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  obtain ⟨j, hsite, hj⟩ := tensorStore_site (sounds hpre) hX he hσ rfl
  rcases ts_site_pc j hj with ⟨h1, h2⟩ | h1
  · exfalso
    rw [← hsite] at h1 h2
    obtain ⟨-, j0, s0, -, -, -, hI, -⟩ := hst.of_pc_store h1 h2
    exact (Store.storeOwes hpre hX).ts_out _ i d pc al sp x y z _ hg hσ (hI hub) he hw
      ⟨s, hs, h, hh, v, k, b, hb, rfl⟩
  · rw [← hsite] at h1
    obtain ⟨j0, s0, past, hj0, -, -⟩ := hst.of_pc_epilogue (by omega) (.inr (by omega))
    have h := Epilogue.final_slots hpre hX hg ⟨s0, past.state, past.into⟩ hj0 hh hb he hw
    rw [h] at hrl
    exact (Option.some.inj hrl).symm

/-- **What the store leader reads from the output buffers** (`Values.Ends.LeaderReads`): the
protocol layer's read-back `UnionFacts.leader_read`, with the content of the compute threads'
writes of the output stage (`OutStage`, the field `stage` of `OutContent`). -/
theorem leaderReads {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (C : StoreCover L X O) (hstage : OutStage P L X O) : LeaderReads P L X := by
  intro s h hs hh j pcr ar br b off hrd hloc hsz hpolls hlive
  exact U.leader_read C F.life F.load F.store F.state F.init F.bars (noEvents hX) hX hpre.block
    (F.syncGuarded hpre hX) (fun _ _ _ _ _ => no_rmw hX) (blockOf_lt hpre hs hh) hrd (stageOf b)
    (b / 2) off (outStage P s h b) hpolls hloc hsz fun n hn ga iw aw bw =>
      hstage hs hh b (off + n) (by omega) (hlive n hn) ga iw aw bw

/-- **The thread is followed through each read of the store leader's vector load.** A state at
the `m`-th element read with an event is `m` events after a state at the first one (the
field `reads` of `Store.storeOwes`); the reads from there on return pairs of bfloat16 payloads
of outputs (its field `chunk`, with `LeaderReads`), so each rebuilds into a pair and, after
the fourth, the
four unpacks succeed (`Values/Ends/StorePath.lean: chunk_next0` to `chunk_next3`). This is the
per-read form of `Values.Ends.chunk_alive`, which needs all four reads at once. -/
theorem read_alive (hrd : LeaderReads P L X) {k m : Nat} {s : D}
    {e : Event} (hσ : At (code L) X g k s) (hm : readIdx s.site = some m)
    (he : X.get (g, k) = some e) :
    ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') := by
  have SO := Store.storeOwes hpre hX
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hm4, h1, h2⟩ := read_site_pc hm
  obtain ⟨hg, k0, hen, hj, hI, -⟩ := store_entered hpre hX (Nat.le_of_lt hlt) hσ h1 h2
  obtain ⟨hmk, ⟨d0, hσ0, hs0⟩, hrds⟩ :=
    SO.reads g k0 k s e m hg hen hj hσ (hI (noUb_of_lt hX hlt)) hm he
  -- the chunk of the vector load, from its first read
  have hpc0 := load177_pc
  rw [← hs0] at hpc0
  obtain ⟨-, k1, hen1, hj1, hI1, hW1⟩ :=
    store_entered hpre hX (show k - m ≤ (X.tr g).length by omega) hσ0 hpc0.1 hpc0.2
  obtain ⟨hlead, t', row, c', hrow, hc', hlive, hreads, -⟩ :=
    SO.chunk g k1 (k - m) d0 hg hen1 hj1 (by omega) hσ0 hW1 hI1 hs0
  obtain ⟨hsq, -, hbl⟩ := Values.Ends.block_eq (P := P) hblock hgrid hg
  have hread := Values.Ends.leaderReads_at hrd hblock hgrid hg hlead
  have hdiv : g / L.block = blockOf P (Values.seqOf P L g) (Values.headOf P L g) := hbl.symm
  -- what each of the reads returns
  have key : ∀ n ≤ m, ∀ (pcn : Nat) (an : Acc) (bn : List (Option Byte)),
      X.get (g, k - m + n) = some ⟨pcn, .rd an bn⟩ →
      rebuild 3 bn = .ok (WarpMatrix.bf16Pair
        (chunkOut P (Values.seqOf P L g) (Values.headOf P L g) (16 * t' + row) c' (2 * n))
        (chunkOut P (Values.seqOf P L g) (Values.headOf P L g) (16 * t' + row) c'
          (2 * n + 1))) := by
    intro n hn pcn an bn hen'
    obtain ⟨hsz, hloc, hpolls⟩ := hreads n (by omega) pcn an bn hen'
    have hb := hread (k - m + n) pcn an bn t' (16 * row + 256 * c' + 4 * n) hen'
      (by rw [hloc, hdiv]; rfl) (by omega)
      (by
        have hp := hpolls
        unfold Values.Ends.storeFullBar at hp
        rw [hdiv] at hp
        exact hp)
      (fun i hi => by
        have : (16 * row + 256 * c' + 4 * n + i) % 256 / 16 = row := by omega
        omega)
    rw [hsz, Values.Ends.outStage_chunk P _ _ t' hrow (by omega)] at hb
    rw [hb, Values.Ends.rebuild_pair]
  have hk : k + 1 = k - m + m + 1 := by omega
  rw [hk]
  obtain ⟨s0, w, p, x⟩ := d0
  cases hs0
  -- the first read
  obtain ⟨pc0, a0, b0, he0⟩ := hrds 0 (Nat.zero_le _)
  have hσ1 := (Values.Ends.stateAt_step he0 hσ0).trans
    (Values.Ends.chunk_next0 (key 0 (Nat.zero_le _) _ _ _ he0))
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact ⟨_, hσ1⟩
  -- the second read
  obtain ⟨pc1, a1, b1, he1⟩ := hrds 1 hm1
  have hσ2 := (Values.Ends.stateAt_step he1 hσ1).trans
    (Values.Ends.chunk_next1 (key 1 hm1 _ _ _ he1))
  rcases Nat.lt_or_ge 1 m with hm2 | hm2
  swap
  · obtain rfl : m = 1 := by omega
    exact ⟨_, hσ2⟩
  -- the third read
  obtain ⟨pc2, a2, b2, he2⟩ := hrds 2 hm2
  have hσ3 := (Values.Ends.stateAt_step he2 hσ2).trans
    (Values.Ends.chunk_next2 (key 2 hm2 _ _ _ he2))
  rcases Nat.lt_or_ge 2 m with hm3 | hm3
  swap
  · obtain rfl : m = 2 := by omega
    exact ⟨_, hσ3⟩
  -- the fourth read, and the four unpacks
  obtain rfl : m = 3 := by omega
  obtain ⟨pc3, a3, b3, he3⟩ := hrds 3 (Nat.le_refl _)
  obtain ⟨d4, hn, -, -⟩ := Values.Ends.chunk_next3 (L := L) (g := g) (w := w) (p := p) (x := x)
    (pc := pc3) (a := a3)
    (fun n => chunkOut P (Values.seqOf P L g) (Values.headOf P L g) (16 * t' + row) c' (2 * n))
    (fun n => chunkOut P (Values.seqOf P L g) (Values.headOf P L g) (16 * t' + row) c'
      (2 * n + 1))
    (key 3 (Nat.le_refl _) _ _ _ he3)
  exact ⟨d4, (Values.Ends.stateAt_step he3 hσ3).trans hn⟩

end

end ValuesEnds

open ValuesEnds

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-! ### The reference-layer contracts of the store path, and the state copy -/

/-- **`StoreRef` for the whole execution**: a write to global memory is the `(4 + i)`-th event
after a state at the store leader's vector load, and the twelve events of a chunk at the
vector load are the four 4-byte reads of the chunk's 16 bytes of the output stage and the
eight 2-byte stores of its outputs. -/
theorem storeRef : Values.Ends.StoreRef P L X :=
  storeRef_of hpre hX (Store.storeOwes hpre hX) (computeOwes hpre hX)

/-- **`StoreCtl` for the whole execution**: the control half of the three families of stores
of data registers (a conversion store, a final store, an element store of a partial tile): if
the source register converts to the store's width, the event is the write of its bytes; and
where a conversion store and an element store come from. -/
theorem storeCtl : Values.Ends.StoreCtl L X :=
  storeCtl_of hpre hX (Store.storeOwes hpre hX)

/-- **The field `acc` of `Values.ReadBack`**: a 16-byte read by a compute thread of a row of
the bfloat16 state copy `state_acc` of its block returns the bytes of the thread's own last
16-byte write of that row, or, when it has made no 16-byte write of the row yet (the first
tile), the bytes the conversion loop left there: the bfloat16 payloads of the initial state.
It remains to show the protocol contracts `F`, `U`, `C` (assembly groups A, B, C1) and the
two hypotheses of the sources (group D). -/
theorem readBack_acc {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (C : StoreCover L X O) (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) :
    ∀ g k pc a bs o, g % L.block < 128 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, P.sharedBase + o⟩ → a.size = 16 → o + 16 ≤ 32768 →
      (∃ k' < k, ∃ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ ∧ a'.loc = a.loc ∧
          a'.size = 16 ∧ bs = bs'.map some ∧
          ∀ k'', k' < k'' → k'' < k → ∀ pc'' a'' bs'',
            X.get (g, k'') = some ⟨pc'', .wr a'' bs''⟩ → a''.size = 16 → a''.loc ≠ a.loc) ∨
        ((∀ k' < k, ∀ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ → a'.size = 16 →
            a'.loc ≠ a.loc) ∧
          bs = (List.range 16).map fun i =>
            Values.accInitByte P (Values.seqOf P L g) (Values.headOf P L g) (o + i)) :=
  readBack_acc_of hpre hX F U C hSI hW (Store.storeOwes hpre hX) (computeOwes hpre hX)

/-! ### The fields `final` and `elem` of `OutContent` -/

/-- **The field `final` of `Protocol.OutContent`**: the owning compute thread's last write in
the epilogue of the shared byte that a final-state store copies to byte `b` of entry `(v, k)`
carries the byte of the binary32 payload of the state after the last token. It remains to show
that the carries hold that state at the first final store (`FinalCarries`: the value induction
of the tile loop). -/
theorem out_final' (hfin : FinalCarries P L X) {O : Owners}
    {s h b i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} {v k : Fin 128}
    (hs : s < P.sequences) (hh : h < P.heads) (hb4 : b < 4)
    (hst : X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩)
    (hwl : TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b))
    (hrl : TensorStore.readLoc sp x y z = some l) (ga : Fin 128) (iw : Nat) (aw : Acc)
    (bw : List Byte) (hown : O.final l = ga.val)
    (hlast : FinalLast L X (blockOf P s h) ga l iw aw bw) :
    wbyte aw bw l = some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b) :=
  Values.Ends.out_final (ValuesEnds.followed hpre hX) (finalRef hpre hX) hfin
    (finalSlots hpre hX) hpre.block (sharedBase_mod hpre) hs hh hb4 hst hwl hrl ga iw aw bw
    hown hlast

/-- **The field `elem` of `Protocol.OutContent`**: a write event of the store leader that
covers an output byte carries the byte of the bfloat16 payload of the specified output there,
given that the leader's earlier reads of live rows of the output buffers returned the specified
content of their tiles. -/
theorem out_elem' {s h t k i pc : Nat} {a : Acc} {bs : List Byte} {v : Fin 128}
    (hs : s < P.sequences) (hh : h < P.heads) (ht : t < P.length s) (hk : k < 2)
    (hw : X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .wr a bs⟩)
    (hc : a.Covers ((P.outLoc s h t v).at k))
    (hread : ∀ j < i, ∀ (pcr : Nat) (ar : Acc) (br : List (Option Byte)) (b off : Nat),
      X.get (storeLeader L (blockOf P s h), j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P s h) (stageOf b).val off → off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P s h))
        ((X.tr (storeLeader L (blockOf P s h))).take j) = b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length s) →
        br = (List.range ar.size).map fun n => outStage P s h b (off + n)) :
    wbyte a bs ((P.outLoc s h t v).at k) =
      some ((Value.float .bf16 (P.output s h t v)).byteAt k) :=
  Values.Ends.out_elem (ValuesEnds.followed hpre hX) (storeRef hpre hX) hpre.block hs hh ht hk
    hw hc hread

/-! ### The data half of "no undefined-behaviour event", per field of `DataHalf` -/

/-- **`DataHalf.convLoad`**: after a conversion load the successor is followed (the bytes read
are a binary32 payload of the initial state, which `cvt.rn.bf16.f32` narrows). -/
theorem dataHalf_convLoad {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) :
    ∀ g k s e (j : Fin 10), g < L.threads →
      Frame.stateAt (code L) X g k = some (some s) → s.site = .load ⟨21 + j.val, by omega⟩ →
      X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') := by
  intro g k s e j _ hσ hs he
  obtain ⟨el, -, d', hσ', -⟩ := Values.Ends.conv_alive (P := P) (convRef hpre hX)
    (earlyRead hpre hX F U hSI hW) (sharedBase_mod hpre) j hσ hs he
  exact ⟨d', hσ'⟩

/-- **`DataHalf.convStore`**: a conversion store is not undefined behaviour (its source
register holds the bfloat16 payload that the conversion load before it produced). -/
theorem dataHalf_convStore {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) :
    ∀ g k s e (j : Fin 10), g < L.threads →
      Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨j.val, by omega⟩ →
      X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  intro g k s e j _ hσ hs he
  obtain ⟨⟨k0, d0, rfl, hσ0, hs0⟩, hctl⟩ := storeCtl_conv hpre hX j hσ hs he
  obtain ⟨e0, he0⟩ := Values.Ends.get_of_lt he (Nat.lt_succ_self k0)
  obtain ⟨el, -, d', hσ', -, hx, -⟩ := Values.Ends.conv_alive (P := P) (convRef hpre hX)
    (earlyRead hpre hX F U hSI hW) (sharedBase_mod hpre) j hσ0 hs0 he0
  rw [hσ] at hσ'
  cases hσ'
  obtain ⟨a, ha⟩ := hctl _ (Values.Ends.conv_store_ok hx)
  exact Values.Ends.wr_not_ub ha

/-- **`DataHalf.carryLoad`**: the bytes that a carry load of a compute thread reads rebuild to
a 32-bit value (the binary32 payload of an entry of the initial state). -/
theorem dataHalf_carryLoad {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) :
    ∀ g k s (j : Fin 128) pc a bs, g < L.threads → g % L.block < 128 →
      Frame.stateAt (code L) X g k = some (some s) → s.site = .load ⟨31 + j.val, by omega⟩ →
      X.get (g, k) = some ⟨pc, .rd a bs⟩ → ∃ v, ldVal .same 32 bs = .ok v := by
  intro g k s j pc a bs _ hc hσ hs he
  have hs' : s.site = carrySite j.val := by
    rw [hs]
    simp only [carrySite, j.isLt, ↓reduceDIte]
  obtain ⟨a', bs', h, hok⟩ := Values.Ends.carry_load_ok (P := P) (carryRef hpre hX)
    (earlyRead hpre hX F U hSI hW) (sharedBase_mod hpre) j hc hσ hs' he
  cases h
  exact ⟨_, hok⟩

/-- **`DataHalf.finalStore`**: a final store of a compute thread is not undefined behaviour
(its carry register holds a binary32 payload). It remains to show `FinalCarries`. -/
theorem dataHalf_finalStore (hfin : FinalCarries P L X) :
    ∀ g k s e (j : Fin 128), g < L.threads → g % L.block < 128 →
      Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨18 + j.val, by omega⟩ →
      X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  intro g k s e j _ hc hσ hs he
  have hs' : s.site = finalSite j := hs
  have hk : k ≤ (X.tr g).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨a, ha⟩ := storeCtl_final hpre hX j hσ hs' he
    (Values.Ends.final_store_ok (ValuesEnds.followed hpre hX) (finalRef hpre hX) hfin j hc hk hσ
      hs')
  exact Values.Ends.wr_not_ub ha

/-- **`DataHalf.elemRead`**: after each of the four element reads of the store leader's vector
load the successor is followed. It remains to show `LeaderReads` (`ValuesEnds.leaderReads`). -/
theorem dataHalf_elemRead (hrd : LeaderReads P L X) :
    ∀ g k s e, g < L.threads →
      Frame.stateAt (code L) X g k = some (some s) → ElemReadSite s.site →
      X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') := by
  intro g k s e _ hσ hsite he
  obtain ⟨m, hm⟩ := readIdx_of_site hsite
  exact read_alive hpre hX hrd hσ hm he

/-- **`DataHalf.elemStore`**: an element store of a partial last tile is not undefined
behaviour (its source register holds the bfloat16 payload of an output). It remains to show
`LeaderReads` (`ValuesEnds.leaderReads`). -/
theorem dataHalf_elemStore (hrd : LeaderReads P L X) :
    ∀ g k s e (i : Fin 8), g < L.threads →
      Frame.stateAt (code L) X g k = some (some s) → s.site = .store ⟨10 + i.val, by omega⟩ →
      X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  intro g k s e i _ hσ hs he
  exact Values.Ends.elem_store_not_ub (ValuesEnds.followed hpre hX) (storeRef hpre hX)
    (storeCtl hpre hX) hrd hpre.block hpre.grid i hσ hs he

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end
