-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync

section

public section

/-! # Warpgroup 2's loads: the words read and valid data

The vocabulary of the dequantizer's value export (`dq_store_value`, `Dequant/Export/Value.lean`):
the pcs of a lane's scale loads (`dqScalePc r`, one `ld.shared.v4.b32`: four events), raw loads
(`dqRawPc r s`, `ld.shared.b64`) and chunk stores (`dqStorePc r s`, `st.shared.b128`); the word the
bytes of a read rebuild to (`readWord`); a thread's last events at a pc before an event
(`lastAt`); the raw word and the sixteen scale bytes (element 0 lowest) such loads read
(`rawWordOf`, `scaleWordOf`); and valid data before an event (`DqValid`: every raw word read is
a 64-bit word of e4m3 bytes other than NaN (`0x7f`, `0xff`), every scale element a 32-bit word
of bytes below 255).

`DqValid` is the validity guard itself, a trace predicate defined on every execution (domain
`consistent`); the statements that assume it are `valid-rows`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The pc of row `r`'s scale load (`ld.shared.v4.b32`, four elements). -/
@[expose]
def dqScalePc (r : Nat) : Nat := 2695 + 225 * r
/-- The pc of row `r`'s raw load `s` (`ld.shared.b64`). -/
@[expose]
def dqRawPc (r s : Nat) : Nat :=
  if s = 0 then 2729 + 225 * r else if s = 1 then 2737 + 225 * r else 2760 + 225 * r + 24 * (s - 2)
/-- The pc of row `r`'s chunk store `s` (`st.shared.b128`). -/
@[expose]
def dqStorePc (r s : Nat) : Nat := 2752 + 225 * r + 24 * s - (if s = 7 then 1 else 0)

/-- The `n`-bit word a value is. -/
@[expose]
def bitsWord (n : Nat) : Value → Option Nat
  | .bits m x => if m = n ∧ x.toNat < 2 ^ n then some x.toNat else none
  | _ => none

/-- The `n`-bit word the bytes of a read event rebuild to. -/
@[expose]
def readWord (n : Nat) (e : Event) : Option Nat :=
  match e.kind with
  | .rd _ bs => (rebuild 3 bs).toOption.bind (bitsWord n)
  | _ => none

/-- The last `n` elements of a list. -/
@[expose]
def lastN {α : Type} (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- The last `n` events of thread `g` at pc `p` before its event `k`, in trace order. -/
@[expose]
def lastAt (X : Execution) (g k p n : Nat) : List Event :=
  lastN n (((X.tr g).take k).filter fun e => decide (e.pc = p))

/-- The raw word one load read. -/
@[expose]
def rawWordOf : List Event → Nat
  | [e] => (readWord 64 e).getD 0
  | _ => 0

/-- The sixteen scale bytes four loads read, element 0 lowest. -/
@[expose]
def scaleWordOf : List Event → Nat
  | [e0, e1, e2, e3] =>
    (readWord 32 e0).getD 0 + 256 ^ 4 * ((readWord 32 e1).getD 0 +
      256 ^ 4 * ((readWord 32 e2).getD 0 + 256 ^ 4 * (readWord 32 e3).getD 0))
  | _ => 0

/-- **Valid data** before event `k` of thread `g`: each raw load read a 64-bit word of e4m3 bytes
other than NaN, each scale load a 32-bit word of bytes below 255. -/
@[expose]
def DqValid (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e →
    (∀ r s, r < 4 → s < 8 → e.pc = dqRawPc r s →
      ∃ x, readWord 64 e = some x ∧ ∀ i < 8, x / 256 ^ i % 256 ≠ 127 ∧ x / 256 ^ i % 256 ≠ 255) ∧
    (∀ r, r < 4 → e.pc = dqScalePc r →
      ∃ w, readWord 32 e = some w ∧ ∀ i < 4, w / 256 ^ i % 256 < 255)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The TMA lane's coordinate loads and gathers: vocabulary

The pcs of the TMA lane's load of coordinate quadruple `q` (`ld.shared.v4.b32`, four events) and
of its gather `q` (`cp.async.bulk.tensor` gather4 with the column origin and the four row words),
the word a read event returns (`rdVal`), the four words of the last load of quadruple `q` before an
event (`coordWords`), and a word as the signed 32-bit coordinate a gather records (`wordInt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The pc of the load of coordinate quadruple `q`. -/
@[expose]
def coordLoadPc (q : Nat) : Nat :=
  if q = 0 then 2250 else if q = 1 then 2254 else 2254 + 3 * q

/-- The pc of the gather of quadruple `q`. -/
@[expose]
def gatherPc (q : Nat) : Nat := if q = 15 then 2303 else 2259 + 3 * q

/-- The word a read event returns: its bytes rebuilt (the default when they do not rebuild). -/
@[expose]
def rdVal (e : Event) : Value :=
  match e.kind with
  | .rd _ bs => (rebuild 3 bs).toOption.getD (.pred false)
  | _ => .pred false

/-- The four words of the last load of quadruple `q` before event `k` of thread `g`. -/
@[expose]
def coordWords (X : Execution) (g k q : Nat) : List Value :=
  (lastAt X g k (coordLoadPc q) 4).map rdVal

/-- A 32-bit word as the signed coordinate a gather records. -/
@[expose]
def wordInt : Value → Int
  | .bits 32 z => (BitVec.ofNat 32 (truncBits 32 z).toNat).toInt
  | _ => 0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The coordinate words the TMA lane reads: vocabulary

`CoordWordsBits L X`: every read of the TMA warp's code (the coordinate loads) returns four bytes
that rebuild a 32-bit word (the bytes are those of 32-bit words the index warp stored). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The TMA warp's reads rebuild 32-bit words.** -/
@[expose]
def CoordWordsBits (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)},
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → MbarRow.TmaAt L g pc →
      ∃ z, rebuild 3 bs = .ok (.bits 32 z)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end
