-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Contracts
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
public import Kernels.FlashKdaFwd.Proof.Ref.Assembly_DirectData

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf)

/-! # Store phase facts supplied to the assembly -/

section

public section

/-! # The Store share of the direct safety facts

`Proof/Top/Wire.lean: DirectFacts` lists the fields of the safety facts that the protocol
contract does not give: footprints of memory accesses, operands of tensor copies, absence of
undefined-behaviour events. This file proves the share of the Store phase. Every theorem is
about an operation whose issuing event is fired at a followed state that satisfies the phase
invariant (`hσ : Frame.stateAt (code L) X g k = some (some s)`, `hI : Inv P X g k s`).

What the phase touches (`Touch`, `touch_store`, `memTouches_store`): the four 4-byte element
reads of a chunk of a partial tile (`rdAcc`: shared memory of the thread's own block), the
2-byte global stores of a chunk (`wrAcc`: output bytes), and the bytes of a tensor store of a
full tile (`tileSpec`: a shared source byte, a global destination byte).

* `memSpaces_store`: field `memSpaces`.
* `sharedFrame_store`: field `sharedFrame` (the bytes are in an output buffer: offsets 86912
  to 95104 of the window; `shared_touch`).
* `global_touch`, `writeFrame_store`: field `writeFrame`: a global byte the phase touches is an
  output byte of a token of the thread's own sequence and head.
* `global_write`: for the field `globalReadFrame`: an operation of the phase that touches a
  global byte is a write intent (the phase reads no global memory).
* `write_intent`, `globalWriteOnce_store`: field `globalWriteOnce` inside one thread: two write
  intents issued in the phase that cover one global byte are one.
* `storeBounds_store`: field `storeBounds`.
* `noUb_store`: field `storeNoUb`, control half: an undefined-behaviour event is at a global
  store whose source register does not convert to 16 bits.

**`globalWriteOnce` across threads** (for the assembly): by `global_touch` a global byte that
a thread `g` touches in this phase is `(P.outLoc (seqOf P g) (headOf P g) tok v).at z` with
`tok < P.length (seqOf P g)`; `Protocol.outLoc_at_inj` turns an equality of two such bytes
into equal sequences and heads, hence equal blocks (`blockOf_cta`), and the store leader of a
block is one thread (`leader_at`). Against the final-state stores of the epilogue: those write
`P.StateByte`s, which are apart from the output bytes by `Pre.outputApartFinal`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.Flow PTX.Kernels.FlashKdaFwd.Frame PTX.Flow.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar storeLeader bar0Before covers_one)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **What an operation of the phase touches**: four bytes of an element of a chunk of the
output stage, the two bytes of an output feature of a token of the sequence, or one byte that a
tensor store of a full tile reads or writes. -/
@[expose]
def Touch (P : Params) (g : Nat) (a : Acc) : Prop :=
  (∃ t row c m, m < 4 ∧ row < 16 ∧ c < 16 ∧ a = rdAcc P g t row c m) ∨
  (∃ t row c j, P.length (seqOf P g) < 16 * t + 16 ∧ 16 * t + row < P.length (seqOf P g) ∧
    c < 16 ∧ j < 8 ∧ a = wrAcc P g t row c j) ∨
  ∃ t i, i < 16 ∧ 16 * t + 16 ≤ P.length (seqOf P g) ∧ a.size = 1 ∧ ∃ x y z,
    TensorStore.readLoc (tileSpec P g t i) x y z = some a.loc ∨
      TensorStore.writeLoc (tileSpec P g t i) x y z = some a.loc

/-- **A global byte that the phase touches is an output byte of the thread's own sequence and
head**: byte `z` of feature `v` of a token `tok` of the sequence. -/
theorem global_touch (hpre : Pre P L mem0) (hg : g < L.threads) {a : Acc} {l : Loc}
    (ht : Touch P g a) (hc : a.Covers l) (hgl : l.space = .global) :
    ∃ tok < P.length (seqOf P g), ∃ v : Fin 128, ∃ z < 2,
      l = (P.outLoc (seqOf P g) (headOf P g) tok v).at z := by
  rcases ht with ⟨t, row, c, m, -, -, -, rfl⟩ | ⟨t, row, c, j, -, hrow, hc', hj, rfl⟩ |
    ⟨t, i, hi, hfull, hs, x, y, z, h | h⟩
  · have h1 : l.space = .shared := hc.1
    rw [hgl] at h1
    cases h1
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨sp, ct, ad⟩ := l
    simp only [wrAcc] at h1 h2 h3 h4
    subst h1 h2
    refine ⟨16 * t + row, hrow, ⟨8 * c + j, by omega⟩, ad - (P.outputBase + 256 *
      ((firstToken P.length (seqOf P g) + (16 * t + row)) * P.heads + headOf P g) +
      2 * (8 * c + j)), by omega, ?_⟩
    simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  · have h1 := (readLoc_range h).1
    rw [covers_one hs hc, hgl] at h1
    cases h1
  · obtain ⟨hx, hy, hz⟩ := tileSpec_lt (.inl h)
    rw [(tileSpec_slot hpre hg hi hfull hx hy hz).1] at h
    rw [← covers_one hs hc, ← Option.some.inj h]
    exact ⟨16 * t + y, by omega, ⟨8 * i + x, by omega⟩, z, hz, rfl⟩

/-- **A shared byte that the phase touches is a byte of an output buffer** of the thread's own
block: inside the data part of the window. -/
theorem shared_touch (hpre : Pre P L mem0) {a : Acc} (ht : Touch P g a)
    (hsh : a.loc.space = .shared) :
    a.loc.cta = g / L.block ∧ P.sharedBase + 86912 ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 95104 := by
  rcases ht with ⟨t, row, c, m, hm, hrow, hc, rfl⟩ | ⟨t, row, c, j, -, -, -, -, rfl⟩ |
    ⟨t, i, hi, hfull, hs, x, y, z, h | h⟩
  · have h2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨(block_div hpre).symm, ?_, ?_⟩ <;> (simp only [rdAcc]; omega)
  · cases hsh
  · obtain ⟨-, h2, h3, h4⟩ := readLoc_range h
    have h256 : mapBytes 10 = 256 := rfl
    have h2' : t % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [h256] at h4
    rw [block_div hpre]
    exact ⟨h2, by omega, by omega⟩
  · rw [Execution.store_writeLoc_global h] at hsh
    cases hsh

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **What an event of the phase accesses or issues an access of.** -/
theorem touch_store {k : Nat} {e : Event} {a : Acc} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (ha : AccessOf e a ∨ AsyncOf e a) : Touch P g a := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  cases pos with
  | entry => cases hev; rcases ha with ha | ha <;> exact ha.elim
  | wait t => obtain ⟨ok, rfl⟩ := hev; rcases ha with ha | ha <;> exact ha.elim
  | ts t i =>
    cases hev
    rcases ha with ha | ha
    · exact ha.elim
    · exact .inr (.inr ⟨t, i.val, i.isLt, hr.pos.2.1, ha.1, ha.2⟩)
  | commit t => cases hev; rcases ha with ha | ha <;> exact ha.elim
  | ld0 t row c =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    rcases ha with ha | ha
    · exact .inl ⟨t, row, c, 0, by decide, by omega, hc, ha⟩
    · exact ha.elim
  | ld1 t row c v0 =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    rcases ha with ha | ha
    · exact .inl ⟨t, row, c, 1, by decide, by omega, hc, ha⟩
    · exact ha.elim
  | ld2 t row c v0 v1 =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    rcases ha with ha | ha
    · exact .inl ⟨t, row, c, 2, by decide, by omega, hc, ha⟩
    · exact ha.elim
  | ld3 t row c v0 v1 v2 =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    rcases ha with ha | ha
    · exact .inl ⟨t, row, c, 3, by decide, by omega, hc, ha⟩
    · exact ha.elim
  | gst t row c j =>
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    rcases hev with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · rcases ha with ha | ha
      · exact .inr (.inl ⟨t, row, c, j.val, hpart, by omega, hc, j.isLt, ha⟩)
      · exact ha.elim
    · rcases ha with ha | ha <;> exact ha.elim
  | bwait t => cases hev; rcases ha with ha | ha <;> exact ha.elim
  | arrive t => cases hev; rcases ha with ha | ha <;> exact ha.elim

/-- **What a memory operation issued in the phase touches** (`Execution.MemTouches`: thread
accesses, `nc` reads and the stages of asynchronous operations, pending or performed). -/
theorem memTouches_store {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    Touch P g a := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_store hpre hX hg he hσ hI ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_store hpre hX hg hnc hσ hI (.inl rfl)

/-- **`DirectFacts.memSpaces` for the store phase.** -/
theorem memSpaces_store {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    a.loc.space = .shared ∨ a.loc.space = .global := by
  rcases memTouches_store hpre hX hg hr ht hσ hI with ⟨t, row, c, m, -, -, -, rfl⟩ |
    ⟨t, row, c, j, -, -, -, -, rfl⟩ | ⟨t, i, -, -, -, x, y, z, h | h⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl (readLoc_range h).1
  · exact .inr (Execution.store_writeLoc_global h)

/-- **`DirectFacts.sharedFrame` for the store phase**: a shared byte the phase touches is in
the data part of the window of the issuer's own block (in an output buffer: offsets 86912 to
95104). -/
theorem sharedFrame_store {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a) (hsh : a.loc.space = .shared)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  obtain ⟨h1, h2, h3⟩ := shared_touch hpre (L := L) (memTouches_store hpre hX hg hr ht hσ hI) hsh
  exact ⟨h1, by omega, by omega⟩

/-- **`DirectFacts.writeFrame` for the store phase**: a global byte that an operation of the
phase touches is an output byte of a token of the batch. -/
theorem writeFrame_store {r : AsyncCopy.Ref} {a : Acc} {l : Loc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a) (hc : a.Covers l)
    (hgl : l.space = .global) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) : P.OutputByte l := by
  obtain ⟨tok, htok, v, z, hz, rfl⟩ :=
    global_touch hpre hg (memTouches_store hpre hX hg hr ht hσ hI) hc hgl
  exact ⟨seqOf P g, seqOf_lt hpre g, headOf P g, headOf_lt hpre hg, tok, htok, v, z, hz, rfl⟩

/-- **`DirectFacts.storeBounds` for the store phase**: a tensor store at a state of the phase
selects no out-of-bounds element (8 features from `8 i`, the 16 tokens of a full tile, the
thread's head). -/
theorem storeBounds_store {k pc al : Nat} {sp : TensorStore.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
  have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
  have h1 := tok_le hpre g
  have hi := i.isLt
  exact storeOut_noOob (by omega) (by omega) (headOf_lt hpre hg)

/-- **`DirectFacts.storeNoUb`, control half**: an undefined-behaviour event at a state of the
phase is at one of the eight global stores of a chunk, and its fault is that of converting the
store's 16-bit source register to 16 bits. The value layer shows that the register holds a
16-bit payload (`Values/Ends`: with `storeCtl_elem` the event is then a write). -/
theorem noUb_store {k pc : Nat} {f : Fault} {s : D} (he : X.get (g, k) = some ⟨pc, .ub f⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∃ t row c, ∃ j : Fin 8, RefAt P g (.gst t row c j) s ∧ pc = 3025 + j.val ∧
      storeValue 16 (s.x (gstSrc j.val)) = .error f := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, row, c, j, rfl, h1, h2⟩ := ev_ub_inv hev
  exact ⟨t, row, c, j, hr, h1, h2⟩

/-- **The write intents issued in the phase**: a thread write at a global store of a chunk, or
the write stage of slot `(x, y, z)` of a tensor store of a full tile. -/
theorem write_intent {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D} (hr : r.issuer = (g, k))
    (hi : X.Intent r a true) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) :
    (∃ t row c, ∃ j : Fin 8, r = .thread (g, k) ∧ RefAt P g (.gst t row c j) s ∧
      ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) (.gst t row c j) ∧
      a = wrAcc P g t row c j.val ∧ ∃ pc bs, X.get (g, k) = some ⟨pc, .wr a bs⟩) ∨
    (∃ t, ∃ i : Fin 16, ∃ x y z, r = .async (g, k) (.write (.store x y z)) ∧
      RefAt P g (.ts t i) s ∧
      ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) (.ts t i) ∧ a.size = 1 ∧
      TensorStore.writeLoc (tileSpec P g t i.val) x y z = some a.loc ∧
      ∃ pc al sp, X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) := by
  have key : ∀ {e : Event}, X.get (g, k) = some e → ¬ phaseKind e.kind → False := by
    intro e he hk
    obtain ⟨pos, -, -, hev, -⟩ := store_good hpre hX hg he hσ hI
    exact hk (ev_kind hev)
  rcases r with ⟨g', k'⟩ | ⟨⟨g', k'⟩, p⟩
  · obtain ⟨rfl, rfl⟩ : g' = g ∧ k' = k := Prod.mk.inj hr
    rcases hi with ⟨bs, -, hw⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    · cases hw
    · obtain ⟨pos, hr', hl, hev, -⟩ := store_good hpre hX hg he hσ hI
      obtain ⟨t, row, c, j, rfl, -, rfl, -⟩ := ev_wr_inv hev
      exact .inl ⟨t, row, c, j, rfl, hr', hl, rfl, pc, bs, he⟩
    · exact (key he (fun h => h)).elim
  · obtain ⟨rfl, rfl⟩ : g' = g ∧ k' = k := Prod.mk.inj hr
    obtain ⟨hw, hfp⟩ := hi
    cases p with
    | writeCopy =>
      obtain ⟨sp, ⟨pc, he⟩, -⟩ := hfp
      exact (key he (fun h => h)).elim
    | writeLoad x y z =>
      obtain ⟨sp, addr, ⟨pc, he⟩, -⟩ := hfp
      exact (key he (fun h => h)).elim
    | writeStore x y z =>
      obtain ⟨sp, addr, ⟨pc, he⟩, hwl, hs⟩ := hfp
      obtain ⟨pos, hr', hl, hev, -⟩ := store_good hpre hX hg he hσ hI
      obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
      exact .inr ⟨t, i, x, y, z, rfl, hr', hl, hs, hwl, pc, _, _, he⟩
    | writeCta c =>
      obtain ⟨sp, targets, ⟨pc, he⟩, -⟩ := hfp
      exact (key he (fun h => h)).elim
    | writeElem j =>
      obtain ⟨sp, ⟨pc, he⟩, -⟩ := hfp
      exact (key he (fun h => h)).elim
    | _ => first | (cases hw; done) | exact hfp.elim

/-- **`DirectFacts.globalWriteOnce` inside one thread**: two write intents issued at states of
the phase by one thread that cover one global byte are one operation. (Different tiles write
different tokens, the sixteen tensor stores of a tile and the sixteen chunks of a row different
features, the slots of a store and the eight stores of a chunk different bytes; a full tile is
written by tensor stores only and a partial tile by element stores only.) -/
theorem globalWriteOnce_store {r r' : AsyncCopy.Ref} {a a' : Acc} {l : Loc} {k k' : Nat}
    {s s' : D} (hr : r.issuer = (g, k)) (hr' : r'.issuer = (g, k')) (hi : X.Intent r a true)
    (hi' : X.Intent r' a' true) (hc : a.Covers l) (hc' : a'.Covers l)
    (hgl : l.space = .global) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) (hσ' : Frame.stateAt (code L) X g k' = some (some s'))
    (hI' : Inv P X g k' s') : r = r' := by
  have hh := headOf_lt hpre hg
  -- the byte of a write of a chunk
  have gstByte : ∀ {t row c : Nat} {j : Fin 8} {d : D} {b : Acc},
      RefAt P g (.gst t row c j) d → b = wrAcc P g t row c j.val → b.Covers l →
      ∃ z < 2, l = (P.outLoc (seqOf P g) (headOf P g) (16 * t + row)
        ⟨(8 * c + j.val) % 128, Nat.mod_lt _ (by decide)⟩).at z ∧ row < 16 ∧ c < 16 ∧
        P.length (seqOf P g) < 16 * t + 16 ∧ 16 * t + row < P.length (seqOf P g) := by
    intro t row c j d b hrd hb hcov
    subst hb
    obtain ⟨hpart, hrow, hcc, -⟩ := hrd.pos.2
    obtain ⟨h1, h2, h3, h4⟩ := hcov
    obtain ⟨sp, ct, ad⟩ := l
    simp only [wrAcc] at h1 h2 h3 h4
    subst h1 h2
    have hj := j.isLt
    refine ⟨ad - (P.outputBase + 256 * ((firstToken P.length (seqOf P g) + (16 * t + row)) *
      P.heads + headOf P g) + 2 * (8 * c + j.val)), by omega, ?_, by omega, hcc, hpart,
      by omega⟩
    simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  -- the byte of a slot of a tensor store
  have tsByte : ∀ {t : Nat} {i : Fin 16} {x y z : Nat} {d : D} {b : Acc},
      RefAt P g (.ts t i) d → b.size = 1 →
      TensorStore.writeLoc (tileSpec P g t i.val) x y z = some b.loc → b.Covers l →
      x < 8 ∧ y < 16 ∧ z < 2 ∧ 16 * t + 16 ≤ P.length (seqOf P g) ∧
        l = (P.outLoc (seqOf P g) (headOf P g) (16 * t + y)
          ⟨(8 * i.val + x) % 128, Nat.mod_lt _ (by decide)⟩).at z := by
    intro t i x y z d b hrd hs hwl hcov
    have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hrd.pos.2.1
    obtain ⟨hx, hy, hz⟩ := tileSpec_lt (.inl hwl)
    rw [(tileSpec_slot hpre hg i.isLt hfull hx hy hz).1] at hwl
    refine ⟨hx, hy, hz, hfull, ?_⟩
    rw [← covers_one hs hcov, ← Option.some.inj hwl]
    have hi := i.isLt
    simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  rcases write_intent hpre hX hg hr hi hσ hI with
      ⟨t, row, c, j, rfl, hr1, hl1, ha1, pc1, bs1, he1⟩ |
      ⟨t, i, x, y, z, rfl, hr1, hl1, hs1, hw1, pc1, al1, sp1, he1⟩ <;>
    rcases write_intent hpre hX hg hr' hi' hσ' hI' with
      ⟨t', row', c', j', rfl, hr2, hl2, ha2, pc2, bs2, he2⟩ |
      ⟨t', i', x', y', z', rfl, hr2, hl2, hs2, hw2, pc2, al2, sp2, he2⟩
  · -- two element stores
    obtain ⟨z1, hz1, e1, hrow1, hc1, hp1, ht1⟩ := gstByte hr1 ha1 hc
    obtain ⟨z2, hz2, e2, hrow2, hc2, hp2, ht2⟩ := gstByte hr2 ha2 hc'
    obtain ⟨-, -, h3, h4, -⟩ := Protocol.outLoc_at_inj hh hh ht1 ht2 hz1 hz2 (e1.symm.trans e2)
    have h4' := congrArg Fin.val h4
    simp only at h4'
    have hj := j.isLt
    have hj' := j'.isLt
    obtain ⟨rfl, rfl, rfl, hjj⟩ : t = t' ∧ row = row' ∧ c = c' ∧ j.val = j'.val := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    obtain rfl : j = j' := Fin.ext hjj
    have hk : k = k' := nthEv_unique (X := X) (p := isGWrite) he1 (by subst ha1; rfl) he2
      (by subst ha2; rfl) ((congrArg Led.gstores hl1).trans (congrArg Led.gstores hl2).symm)
    rw [hk]
  · -- an element store and a tensor store: one tile is partial, the other full
    exfalso
    obtain ⟨z1, hz1, e1, hrow1, hc1, hp1, ht1⟩ := gstByte hr1 ha1 hc
    obtain ⟨hx, hy, hz, hfull, e2⟩ := tsByte hr2 hs2 hw2 hc'
    obtain ⟨-, -, h3, -⟩ := Protocol.outLoc_at_inj hh hh ht1
      (show 16 * t' + y' < P.length (seqOf P g) by omega) hz1 hz (e1.symm.trans e2)
    omega
  · exfalso
    obtain ⟨hx, hy, hz, hfull, e1⟩ := tsByte hr1 hs1 hw1 hc
    obtain ⟨z2, hz2, e2, hrow2, hc2, hp2, ht2⟩ := gstByte hr2 ha2 hc'
    obtain ⟨-, -, h3, -⟩ := Protocol.outLoc_at_inj hh hh
      (show 16 * t + y < P.length (seqOf P g) by omega) ht2 hz hz2 (e1.symm.trans e2)
    omega
  · -- two tensor stores
    obtain ⟨hx, hy, hz, hfull, e1⟩ := tsByte hr1 hs1 hw1 hc
    obtain ⟨hx', hy', hz', hfull', e2⟩ := tsByte hr2 hs2 hw2 hc'
    obtain ⟨-, -, h3, h4, h5⟩ := Protocol.outLoc_at_inj hh hh
      (show 16 * t + y < P.length (seqOf P g) by omega)
      (show 16 * t' + y' < P.length (seqOf P g) by omega) hz hz' (e1.symm.trans e2)
    have h4' := congrArg Fin.val h4
    simp only at h4'
    have hi1 := i.isLt
    have hi2 := i'.isLt
    obtain ⟨rfl, rfl, hii, rfl⟩ : t = t' ∧ y = y' ∧ i.val = i'.val ∧ x = x' := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    obtain rfl : i = i' := Fin.ext hii
    subst h5
    have hk : k = k' := nthEv_unique (X := X) (p := isTStore) he1 rfl he2 rfl
      ((congrArg Led.tstores hl1).trans (congrArg Led.tstores hl2).symm)
    rw [hk]

/-- **`DirectFacts.globalReadFrame` for the store phase**: the phase reads no global memory, so
an operation of the phase that touches a global byte is a write intent. -/
theorem global_write {r : AsyncCopy.Ref} {a : Acc} {l : Loc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a) (hc : a.Covers l)
    (hgl : l.space = .global) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) : X.Intent r a true := by
  have key : ∀ {e : Event}, X.get (g, k) = some e → ¬ phaseKind e.kind → False := by
    intro e he hk
    obtain ⟨pos, -, -, hev, -⟩ := store_good hpre hX hg he hσ hI
    exact hk (ev_kind hev)
  have hsp : a.loc.space = .global := hc.1.symm.trans hgl
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · rcases r with ⟨g', k'⟩ | ⟨⟨g', k'⟩, p⟩
    · obtain ⟨rfl, rfl⟩ : g' = g ∧ k' = k := Prod.mk.inj hr
      rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, hw, -⟩ | ⟨old, new, pc, he⟩
      · exfalso
        obtain ⟨pos, hr', hl, hev, -⟩ := store_good hpre hX hg he hσ hI
        obtain ⟨t, row, c, m, -, -, -, rfl, -⟩ := ev_rd_inv hev
        cases hsp
      · exact .inr (.inl ⟨bs, hw, rfl⟩)
      · exact (key he (fun h => h)).elim
    · obtain ⟨rfl, rfl⟩ : g' = g ∧ k' = k := Prod.mk.inj hr
      obtain ⟨hw, hfp⟩ := hi
      cases hpw : p.writes with
      | true => exact ⟨hpw.symm, hfp⟩
      | false =>
        exfalso
        cases p with
        | readCopy =>
          rcases hfp with ⟨sp, ⟨pc, he⟩, -⟩ | ⟨pc, he⟩ <;> exact key he (fun h => h)
        | readLoad x y z =>
          obtain ⟨sp, addr, ⟨pc, he⟩, -⟩ := hfp
          exact key he (fun h => h)
        | readStore x y z =>
          obtain ⟨sp, addr, ⟨pc, he⟩, hrl, -⟩ := hfp
          obtain ⟨pos, hr', hl, hev, -⟩ := store_good hpre hX hg he hσ hI
          obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
          rw [(readLoc_range hrl).1] at hsp
          cases hsp
        | readPrefetch x y z =>
          obtain ⟨sp, addr, ⟨pc, he⟩, -⟩ := hfp
          exact key he (fun h => h)
        | oldStore x y z =>
          obtain ⟨sp, addr, ⟨pc, he⟩, hred, -⟩ := hfp
          obtain ⟨pos, hr', hl, hev, -⟩ := store_good hpre hX hg he hσ hI
          obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
          simp [tileSpec, storeSpec] at hred
        | oldElem j =>
          obtain ⟨sp, rr, ⟨pc, he⟩, -⟩ := hfp
          exact key he (fun h => h)
        | mmaRead isB idx =>
          obtain ⟨-, hfp⟩ := hfp
          rcases hfp with ⟨d, sp, acc, mask, ⟨pc, he⟩, -⟩ | ⟨c', k', cta, ⟨pc, he⟩, -⟩ <;>
            exact key he (fun h => h)
        | _ => first | (cases hpw; done) | exact hfp.elim
  · exfalso
    subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact key hnc (fun h => h)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Exports of the Store phase: the value layer's contracts for the partial last tile

The store path of a partial last tile: per live row, sixteen chunks of eight features; per
chunk, one vector load `ld.shared.v4.b32` (instruction 3020: four read events, the sites
`load 177`, `loadEl1 0`, `loadEl2 0`, `loadEl3 0`) and eight `st.global.b16` (instructions 3025
to 3032, the sites `store 10` to `store 17`). The value layer follows the data through the
registers of the store leader and takes from this phase, in `Proof/Values/Ends/Contract.lean`,
the structures `StoreRef` (where the events of a chunk are, and their addresses) and the field
`elem` of `StoreCtl` (the control half of the eight stores). This file proves their shares for
a followed state that satisfies the phase invariant:

* `storeRef_elem` (`StoreRef.elem`): a write is the `(4 + i)`-th event after a state at the
  vector load;
* `storeRef_chunk` (`StoreRef.chunk`): the twelve events after a state at the vector load
  (`chunk_at`: for a given chunk);
* `storeCtl_elem` (`StoreCtl.elem`): a state at store `i` comes `4 + i` events after a state
  at the vector load; if the source register converts to 16 bits, the event is the write of
  its bytes;
* `rd_event`: the event of a state at one of the four read sites is the read of its element
  (control only), with the footprint `rdAcc` (`rdAcc_loc`: in the value layer's terms).

Words: `Values.seqOf P L g`, `Values.headOf P L g` are the value layer's names of the sequence
and the head of the thread's block (`seqOf P g`, `headOf P g` of `Ref/Common.lean` under the
precondition); `Values.Ends.storeFullBar L g t` is `Bar.storeFull` of stage `t % 2` of the
thread's block; `Values.Ends.elemReg i` is the source register `gstSrc i` of store `i`.

**For the assembly of the value-ends contracts** (`Ref/Assembly/ValuesEndsRef.lean:
ValuesEnds.StoreOwes`, proved in `ValuesOwes.lean` from the theorems here), in that structure's
statements: `storeCtl_elem` (field `elem`); `owes_chunk` (field `chunk`: `StoreRef.chunk` for a
state at the vector load of which only the register facts are known, the invariant with its
ledger being available when no undefined-behaviour event precedes the position; there may be no
event at the position); `owes_reads` (field `reads`: a state at the `m`-th element read, `rdIdx`,
with an event, is `m` events after a state at the vector load, and the events from there up to
it are reads); `owes_acc_free` (no access of the phase covers a byte of the bfloat16 state copy
`state_acc`, window offsets below 32768); `owes_ts_out` (no tensor store of the phase writes a
byte of the final state: it writes output bytes, which `Pre.outputApartFinal` keeps apart).

The data conditions are not here: that the bytes of each read rebuild to a value and that the
four loaded words unpack into pairs of 16-bit halves (the machine's run after the fourth read,
`across (Run.r3021_cond …)`), and that the source of a store converts to 16 bits, are the value
layer's. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses storeLeader bar0Before stageOf)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The value layer's sequence and head of a thread's block are those of `Ref/Common.lean`. -/
theorem seqOf_values (hpre : Pre P L mem0) (g : Nat) : Values.seqOf P L g = seqOf P g := by
  simp only [Values.seqOf, seqOf, hpre.block]

theorem headOf_values (hpre : Pre P L mem0) (g : Nat) : Values.headOf P L g = headOf P g := by
  simp only [Values.headOf, headOf, hpre.block]

/-- The source register of store `i` in the value layer's table. -/
theorem elemReg_eq (i : Nat) : Values.Ends.elemReg i = gstSrc i := rfl

/-- The instruction of global store `i`. -/
theorem store_pc (i : Fin 8) : (Site.store ⟨10 + i.val, by omega⟩).pc = 3025 + i.val := by
  fin_cases i <;> rfl

/-- One position is at one place of one chunk. -/
theorem InChunk.inj {t row c n t' row' c' n' : Nat} {pos : Pos} (h : InChunk t row c n pos)
    (h' : InChunk t' row' c' n' pos) : t = t' ∧ row = row' ∧ c = c' ∧ n = n' := by
  cases pos <;> first
    | exact False.elim h
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h
       obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
       exact ⟨rfl, rfl, rfl, rfl⟩)

/-- A position at the vector-load site is the first position of a chunk. -/
theorem pos_of_load {pos : Pos} (h : pos.site = .load 177) : ∃ t row c, pos = .ld0 t row c := by
  cases pos <;> first
    | exact ⟨_, _, _, rfl⟩
    | exact absurd h (by simp [Pos.site])

/-- A position at the site of global store `i` is that store of a chunk. -/
theorem pos_of_store {pos : Pos} {i : Fin 8} (h : pos.site = .store ⟨10 + i.val, by omega⟩) :
    ∃ t row c, pos = .gst t row c i := by
  cases pos with
  | gst t row c j =>
    simp only [Pos.site, Site.store.injEq, Fin.mk.injEq] at h
    obtain rfl : j = i := Fin.ext (by omega)
    exact ⟨_, _, _, rfl⟩
  | _ => exact absurd h (by simp [Pos.site])

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **A state at global store `i` comes `4 + i` events after a state at the vector load** of
its chunk. -/
theorem store_back {k0 k : Nat} {d : D} {t row c : Nat} {i : Fin 8} (hen : Entered P L X g k0)
    (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) (hr : RefAt P g (.gst t row c i) d)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) (.gst t row c i)) :
    ∃ k1 d0, k = k1 + 4 + i.val ∧ Frame.stateAt (code L) X g k1 = some (some d0) ∧
      d0.site = .load 177 := by
  obtain ⟨h1, -, d0, h3, h4, -⟩ := chunk_back hpre hX hg hen hk0 hk hσ hr hl
    (t := t) (row := row) (c := c) (n := 4 + i.val) ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨k - (4 + i.val), d0, by omega, h3, h4.site⟩

/-- **`StoreRef.elem`**: a write event at a state of the phase is the `(4 + i)`-th event after
a state at the vector load (the site `load 177`), for the index `i` of its store. -/
theorem storeRef_elem {k0 k pc : Nat} {a : Acc} {bs : List Byte} {s : D}
    (hen : Entered P L X g k0) (hk0 : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .wr a bs⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∃ k1 d0, ∃ i : Fin 8, k = k1 + 4 + i.val ∧
      Frame.stateAt (code L) X g k1 = some (some d0) ∧ d0.site = .load 177 := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, row, c, j, rfl, -⟩ := ev_wr_inv hev
  obtain ⟨k1, d0, h1, h2, h3⟩ := store_back hpre hX hg hen hk0
    (List.getElem?_eq_some_iff.mp he).1 hσ hr hl
  exact ⟨k1, d0, j, h1, h2, h3⟩

/-- **`StoreCtl.elem`**: a followed state of the phase at the site of global store `i`, with an
event: the state is `4 + i` positions after a state at the vector load; and if the source
register converts to 16 bits, the event is the write of exactly those bytes (the address is an
even output address, so nothing but the value can make the event undefined behaviour). -/
theorem storeCtl_elem {k0 k : Nat} {d : D} {e : Event} (i : Fin 8) (hen : Entered P L X g k0)
    (hk0 : k0 ≤ k) (hσ : Frame.stateAt (code L) X g k = some (some d)) (hI : Inv P X g k d)
    (hs : d.site = .store ⟨10 + i.val, by omega⟩) (he : X.get (g, k) = some e) :
    (∃ k1 d0, k = k1 + 4 + i.val ∧ Frame.stateAt (code L) X g k1 = some (some d0) ∧
      d0.site = .load 177) ∧
    ∀ v', storeValue 16 (d.x (Values.Ends.elemReg i.val)) = .ok v' →
      ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩ := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, row, c, rfl⟩ := pos_of_store (hr.site.symm.trans hs)
  refine ⟨store_back hpre hX hg hen hk0 (List.getElem?_eq_some_iff.mp he).1 hσ hr hl,
    fun v' hv' => ?_⟩
  rw [hs, store_pc i]
  rw [elemReg_eq] at hv'
  rcases hev with ⟨v, hv, rfl⟩ | ⟨f, hf, -⟩
  · rw [hv'] at hv
    cases hv
    exact ⟨_, rfl⟩
  · rw [hv'] at hf
    cases hf

/-- **The event of a state at a read site** (control only): at a state of the phase at one of
the four sites of the vector load, the event is the read of four bytes of element `m` of a
chunk `(t, row, c)` of a live row of the output stage of the partial tile `t`. -/
theorem rd_event {k : Nat} {d : D} {e : Event} {t row c m : Nat} {pos : Pos}
    (hσ : Frame.stateAt (code L) X g k = some (some d)) (hr : RefAt P g pos d)
    (hc : InChunk t row c m pos) (hm : m < 4) (he : X.get (g, k) = some e) :
    ∃ bs, bs.length = 4 ∧ e = ⟨3020, .rd (rdAcc P g t row c m) bs⟩ := by
  have hev := event_shape hpre hX hg he hσ hr
  cases pos <;> first
    | exact False.elim hc
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
       first | exact hev | (exfalso; omega))

omit hX hg in
/-- The footprint of an element read in the terms of the value layer. -/
theorem rdAcc_loc (t row c m : Nat) :
    (rdAcc P g t row c m).size = 4 ∧
      (rdAcc P g t row c m).loc = ⟨.shared, g / L.block,
        L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ := by
  refine ⟨rfl, ?_⟩
  simp only [rdAcc, hpre.sharedBase, block_div hpre, Loc.mk.injEq, true_and]
  omega

/-- **The twelve events after a state at the vector load of the chunk `(t, row, c)`**: the
next four events, where they are reads, are the four 4-byte elements of the 16 bytes at offset
`16 row + 256 c` of output stage `t % 2`, each after `t / 2 + 1` successful polls of the
stage's "full" mbarrier; the eight events after them, where they are writes, are the 2-byte
stores of the outputs of the channels `8 c` to `8 c + 7` of token `16 t + row`. -/
theorem chunk_at {k : Nat} {d : D} {t row c : Nat}
    (hσ : Frame.stateAt (code L) X g k = some (some d)) (hr : RefAt P g (.ld0 t row c) d)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) (.ld0 t row c)) :
    (∀ m < 4, ∀ pc a bs, X.get (g, k + m) = some ⟨pc, .rd a bs⟩ → a.size = 4 ∧
      a.loc = ⟨.shared, g / L.block,
        L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ ∧
      okPolls (Values.Ends.storeFullBar L g t) ((X.tr g).take (k + m)) = t / 2 + 1) ∧
    ∀ i : Fin 8, ∀ pc a bs, X.get (g, k + 4 + i.val) = some ⟨pc, .wr a bs⟩ → a.size = 2 ∧
      ∃ v : Fin 128, v.val = 8 * c + i.val ∧
        a.loc = P.outLoc (Values.seqOf P L g) (Values.headOf P L g) (16 * t + row) v := by
  have hch : InChunk t row c 0 (.ld0 t row c) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  rw [seqOf_values hpre, headOf_values hpre]
  refine ⟨?_, ?_⟩
  · intro m hm pc a bs he
    obtain ⟨s', pos', hσ', hr', hl', hc'⟩ := chunk_fwd hpre hX hg hσ hr hl hch m (by omega) he
      (fun _ _ h => by cases h)
    obtain ⟨bs', -, heq⟩ := rd_event hpre hX hg hσ' hr' hc' hm he
    cases heq
    obtain ⟨-, -, hcnt⟩ := counts_at hpre (L := L) hc'.ne_entry hl'
    have hpoll := (hcnt (stageOf t)).1
    have htile : pos'.tile = t := by
      cases pos' <;> first | exact False.elim hc' | exact hc'.1
    have hpd : pos'.polled = 1 := by
      cases pos' <;> first | exact False.elim hc' | rfl
    rw [htile, hpd] at hpoll
    refine ⟨rfl, (rdAcc_loc hpre t row c m).2, ?_⟩
    show okPolls ((Bar.storeFull (stageOf t)).loc L (g / L.block)) _ = _
    rw [hpoll]
    simp only [uses, stageOf_val]
    omega
  · intro i pc a bs he
    rw [Nat.add_assoc] at he
    obtain ⟨s', pos', hσ', hr', hl', hc'⟩ := chunk_fwd hpre hX hg hσ hr hl hch (4 + i.val)
      (by have := i.isLt; omega) he (fun _ _ h => by cases h)
    obtain rfl := hc'.gst
    have hev := event_shape hpre hX hg he hσ' hr'
    obtain ⟨t2, r2, c2, j2, hpos, -, rfl, -⟩ := ev_wr_inv hev
    cases hpos
    exact ⟨rfl, ⟨8 * c + i.val, by have := i.isLt; omega⟩, rfl, rfl⟩

/-- **`StoreRef.chunk`**: at a state of the phase at the vector load, the thread is the store
leader of its block and there are a tile `t`, a live row `row` of it and a chunk `c` such that
the next four events, where they are reads, are the four 4-byte elements of the 16 bytes at
offset `16 row + 256 c` of output stage `t % 2`, each after `t / 2 + 1` successful polls of the
stage's "full" mbarrier, and the eight events after them, where they are writes, are the 2-byte
stores of the outputs of the channels `8 c` to `8 c + 7` of token `16 t + row`. -/
theorem storeRef_chunk {k : Nat} {d : D} (hσ : Frame.stateAt (code L) X g k = some (some d))
    (hI : Inv P X g k d) (hs : d.site = .load 177) :
    g = storeLeader L (g / L.block) ∧
    ∃ t row c, row < 16 ∧ c < 16 ∧ 16 * t + row < P.length (Values.seqOf P L g) ∧
      (∀ m < 4, ∀ pc a bs, X.get (g, k + m) = some ⟨pc, .rd a bs⟩ → a.size = 4 ∧
        a.loc = ⟨.shared, g / L.block,
          L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ ∧
        okPolls (Values.Ends.storeFullBar L g t) ((X.tr g).take (k + m)) = t / 2 + 1) ∧
      ∀ i : Fin 8, ∀ pc a bs, X.get (g, k + 4 + i.val) = some ⟨pc, .wr a bs⟩ → a.size = 2 ∧
        ∃ v : Fin 128, v.val = 8 * c + i.val ∧
          a.loc = P.outLoc (Values.seqOf P L g) (Values.headOf P L g) (16 * t + row) v := by
  obtain ⟨pos, hr, hl⟩ := hI
  obtain ⟨t, row, c, rfl⟩ := pos_of_load (hr.site.symm.trans hs)
  have hp : Pos.ld0 t row c ≠ .entry := by intro h; cases h
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  obtain ⟨h1, h2⟩ := chunk_at hpre hX hg hσ hr hl
  refine ⟨leader_at hpre hr hp, t, row, c, by omega, hc, ?_, h1, h2⟩
  rw [seqOf_values hpre]
  omega

end

/-! ### For the assembly of the value-ends contracts -/

/-- **The index of an element read of the vector load**, by site: 0 at the load site 177, and
1, 2, 3 at its three continuation sites, which carry the values already read; none at every
other site. (The same function as `Ref/Assembly/ValuesEndsRef.lean: ValuesEnds.readIdx`.) -/
@[expose]
def rdIdx : Site → Option Nat
  | .load j => if j.val = 177 then some 0 else none
  | .loadEl1 _ _ => some 1
  | .loadEl2 _ _ _ => some 2
  | .loadEl3 _ _ _ _ => some 3
  | _ => none

/-- A position whose site is the `m`-th element read is the `m`-th position of a chunk. -/
theorem inChunk_of_rdIdx {pos : Pos} {m : Nat} (h : rdIdx pos.site = some m) :
    ∃ t row c, InChunk t row c m pos ∧ m < 4 := by
  cases pos with
  | ld0 t row c =>
    have h0 : rdIdx (Pos.ld0 t row c).site = some 0 := rfl
    obtain rfl : 0 = m := Option.some.inj (h0.symm.trans h)
    exact ⟨t, row, c, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩
  | ld1 t row c v0 =>
    obtain rfl : 1 = m := Option.some.inj h
    exact ⟨t, row, c, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩
  | ld2 t row c v0 v1 =>
    obtain rfl : 2 = m := Option.some.inj h
    exact ⟨t, row, c, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩
  | ld3 t row c v0 v1 v2 =>
    obtain rfl : 3 = m := Option.some.inj h
    exact ⟨t, row, c, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩
  | _ => cases h

/-- A state determines the chunk of its vector load: the tile, the row and the chunk are read
off the registers `%r1806`, `%r1809`, `%r1811`. -/
theorem ld0_inj (hpre : Pre P L mem0) {t row c t' row' c' : Nat} {d : D}
    (h : RefAt P g (.ld0 t row c) d) (h' : RefAt P g (.ld0 t' row' c') d) :
    t = t' ∧ row = row' ∧ c = c' := by
  have e1 := tile_reg hpre h (by intro h; cases h)
  have e2 := tile_reg hpre h' (by intro h; cases h)
  simp only [Pos.tile] at e1 e2
  obtain ⟨hpart, hrow, hc, k2115, -, k2117, -⟩ := h.pos.2
  obtain ⟨hpart', hrow', hc', k2115', -, k2117', -⟩ := h'.pos.2
  have r1 := congrArg BitVec.toNat (k2115.symm.trans k2115')
  have r2 := congrArg BitVec.toNat (k2117.symm.trans k2117')
  rw [toNat_W (by omega), toNat_W (by omega)] at r1 r2
  refine ⟨e1.symm.trans e2, r1, by omega⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **Field `chunk` of `ValuesEnds.StoreOwes`** (`StoreRef.chunk`, verbatim): for a followed
state at the vector load of which the weak invariant is known (it is at a position of the phase
with the position's register facts, or it is the exit state), and the invariant when no
undefined-behaviour event precedes the position. No event at the position is assumed. -/
theorem owes_chunk {k0 k : Nat} {s : D} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hw : (∃ pos, RefAt P g pos s) ∨ Exit P g s)
    (hinv : (∀ i < k, ∀ pc f, X.get (g, i) ≠ some ⟨pc, .ub f⟩) → Inv P X g k s)
    (hs : s.site = .load 177) :
    g = storeLeader L (g / L.block) ∧
    ∃ t row c, row < 16 ∧ c < 16 ∧ 16 * t + row < P.length (Values.seqOf P L g) ∧
      (∀ m < 4, ∀ pc a bs, X.get (g, k + m) = some ⟨pc, .rd a bs⟩ → a.size = 4 ∧
        a.loc = ⟨.shared, g / L.block,
          L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ ∧
        okPolls (Values.Ends.storeFullBar L g t) ((X.tr g).take (k + m)) = t / 2 + 1) ∧
      ∀ i : Fin 8, ∀ pc a bs, X.get (g, k + 4 + i.val) = some ⟨pc, .wr a bs⟩ → a.size = 2 ∧
        ∃ v : Fin 128, v.val = 8 * c + i.val ∧
          a.loc = P.outLoc (Values.seqOf P L g) (Values.headOf P L g) (16 * t + row) v := by
  obtain ⟨pos, hr⟩ : ∃ pos, RefAt P g pos s := by
    rcases hw with h | h
    · exact h
    · rw [h.site] at hs
      cases hs
  obtain ⟨t, row, c, rfl⟩ := pos_of_load (hr.site.symm.trans hs)
  have hp : Pos.ld0 t row c ≠ .entry := by intro h; cases h
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  -- with an event at or after the position, the invariant holds at the position
  have hled : ∀ {j : Nat} {e : Event}, k ≤ j → X.get (g, j) = some e →
      ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) (.ld0 t row c) := by
    intro j e hkj he
    obtain ⟨pos', hr', hl'⟩ := hinv fun i hi pc f h => by
      have := Ref.le_ub_index hX h he
      omega
    obtain ⟨t', row', c', rfl⟩ := pos_of_load (hr'.site.symm.trans hs)
    obtain ⟨rfl, rfl, rfl⟩ := ld0_inj hpre hr hr'
    exact hl'
  refine ⟨leader_at hpre hr hp, t, row, c, by omega, hc, ?_, ?_, ?_⟩
  · rw [seqOf_values hpre]
    omega
  · intro m hm pc a bs he
    exact (chunk_at hpre hX hg hσ hr (hled (Nat.le_add_right k m) he)).1 m hm pc a bs he
  · intro i pc a bs he
    exact (chunk_at hpre hX hg hσ hr (hled (by omega) he)).2 i pc a bs he

/-- **Field `reads` of `ValuesEnds.StoreOwes`**: a state of the phase at the `m`-th element
read of the vector load, with an event, is `m` events after a followed state at the first one
(the site `load 177`), and the events from there up to this one are reads. -/
theorem owes_reads {k0 k m : Nat} {s : D} {e : Event} (hen : Entered P L X g k0)
    (hk0 : k0 ≤ k) (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hm : rdIdx s.site = some m) (he : X.get (g, k) = some e) :
    m ≤ k ∧ (∃ d0, Frame.stateAt (code L) X g (k - m) = some (some d0) ∧ d0.site = .load 177) ∧
      ∀ n ≤ m, ∃ pc a bs, X.get (g, k - m + n) = some ⟨pc, .rd a bs⟩ := by
  obtain ⟨pos, hr, hl⟩ := hI
  rw [hr.site] at hm
  obtain ⟨t, row, c, hc, hm4⟩ := inChunk_of_rdIdx hm
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨h1, -, d0, hσ0, hr0, hl0⟩ := chunk_back hpre hX hg hen hk0 hk hσ hr hl hc
  -- the event at the position is the read of element `m`
  obtain ⟨bs, -, rfl⟩ := rd_event hpre hX hg hσ hr hc hm4 he
  refine ⟨h1, ⟨d0, hσ0, hr0.site⟩, fun n hn => ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · rw [Nat.sub_add_cancel h1]
    exact ⟨_, _, _, he⟩
  · obtain ⟨en, hen'⟩ : ∃ en, X.get (g, k - m + n) = some en :=
      ⟨_, List.getElem?_eq_getElem (show k - m + n < (X.tr g).length by omega)⟩
    have hub : ∀ pc f, en ≠ ⟨pc, .ub f⟩ := by
      rintro pc f rfl
      have := Ref.le_ub_index hX hen' he
      omega
    obtain ⟨s', pos', hσ', hr', -, hc'⟩ := chunk_fwd hpre hX hg hσ0 hr0 hl0
      (t := t) (row := row) (c := c) ⟨rfl, rfl, rfl, rfl⟩ n (by omega) hen' hub
    obtain ⟨bs', -, rfl⟩ := rd_event hpre hX hg hσ' hr' hc' (by omega) hen'
    exact ⟨_, _, _, hen'⟩

/-- **Field `acc_free` of `ValuesEnds.StoreOwes`**: no access of the phase covers a byte of the
bfloat16 state copy `state_acc` (window offsets below 32768): the element reads are in the
output buffers (from offset 86912), the element stores in global memory. -/
theorem owes_acc_free {k c : Nat} {s : D} {a : Acc} {w : Bool} {l : Loc}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hacc : X.Access (g, k) a w) (hcov : a.Covers l) : ¬ Protocol.InStateAcc L c l := by
  intro hin
  obtain ⟨e, he, ha⟩ := Protocol.intent_issuer (ref := .thread (g, k)) hacc
  have ht := touch_store hpre hX hg he hσ hI ha
  have hsh : a.loc.space = .shared := hcov.1.symm.trans hin.1
  obtain ⟨-, h2, -⟩ := shared_touch hpre (L := L) ht hsh
  have h3 := hcov.2.2.1
  have h4 := hin.2.2.2
  have hsb := hpre.sharedBase
  omega

/-- **Field `ts_out` of `ValuesEnds.StoreOwes`**: no tensor store of the phase writes a byte of
the final state: it writes bytes of the output array, which the precondition keeps apart from
the final-state array. -/
theorem owes_ts_out {k pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hwl : TensorStore.writeLoc sp x y z = some l) : ¬ P.StateByte l := by
  intro hst
  have ht : Touch P g { loc := l, size := 1 } := by
    refine touch_store hpre hX hg he hσ hI (.inr ?_)
    exact ⟨rfl, x, y, z, .inr hwl⟩
  obtain ⟨tok, htok, v, zz, hz, hl⟩ := global_touch hpre hg ht ⟨rfl, rfl, Nat.le_refl _,
    Nat.lt_succ_self _⟩ (Execution.store_writeLoc_global hwl)
  have ho : P.OutputByte l :=
    ⟨seqOf P g, seqOf_lt hpre g, headOf P g, headOf_lt hpre hg, tok, htok, v, zz, hz, hl⟩
  obtain ⟨k1, hk1, e1⟩ := Top.outputByte_range ho
  obtain ⟨k2, hk2, e2⟩ := Top.stateByte_range hst
  have hap := hpre.outputApartFinal
  rw [e1] at e2
  simp only [Loc.mk.injEq, true_and] at e2
  unfold Apart at hap
  omega

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end

public section

/-! # What the Store phase owes the assembly of the value-ends contracts

`Ref/Assembly/ValuesEndsRef.lean` proves the value layer's contracts for the stretches around
the tile loop (`StoreRef`, `StoreCtl`, …) for a whole execution, and states what it needs of the
Store phase as the structure `ValuesEnds.StoreOwes P L X` (five fields about the store path of
a partial last tile: the element stores, the twelve events of a chunk, the element reads, and
two facts that tell the phase's accesses and tensor stores from those of other phases). This
file proves the structure from the precondition and consistency:

    theorem storeOwes (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        Assembly.ValuesEnds.StoreOwes P L X

Each field is a theorem of `Ends.lean` (`storeCtl_elem`, `owes_chunk`, `owes_reads`,
`owes_acc_free`, `owes_ts_out`), stated there without the assembly's vocabulary; here
`readIdx_eq` identifies the assembly's index of a read site (`ValuesEnds.readIdx`) with
`Ends.lean: rdIdx`, and the assembly's `StoreWeak` (the state is at a position with its register
facts, or it is the exit state) and `NoUb X g k` (no undefined-behaviour event among the first
`k` events of the thread) unfold to the hypotheses of `owes_chunk`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The assembly's index of an element-read site is `rdIdx`. -/
theorem readIdx_eq (s : Site) : Assembly.ValuesEnds.readIdx s = rdIdx s := by
  cases s <;> rfl

/-- **What the Store phase owes the assembly of the value-ends contracts**
(`Ref/Assembly/ValuesEndsRef.lean`), from the precondition and consistency. -/
theorem storeOwes (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    Assembly.ValuesEnds.StoreOwes P L X where
  elem := fun _ _ _ _ _ i hg hen hk0 hσ hI hs he =>
    storeCtl_elem hpre hX hg i hen hk0 hσ hI hs he
  chunk := fun _ _ _ _ hg hen hk0 hk hσ hW hinv hs =>
    owes_chunk hpre hX hg hen hk0 hk hσ hW hinv hs
  reads := fun _ _ _ s _ _ hg hen hk0 hσ hI hm he =>
    owes_reads hpre hX hg hen hk0 hσ hI ((readIdx_eq s.site).symm.trans hm) he
  acc_free := fun _ _ _ _ _ _ _ hg hσ hI hacc hcov => owes_acc_free hpre hX hg hσ hI hacc hcov
  ts_out := fun _ _ _ _ _ _ _ _ _ _ hg hσ hI he hwl => owes_ts_out hpre hX hg hσ hI he hwl

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end

end
