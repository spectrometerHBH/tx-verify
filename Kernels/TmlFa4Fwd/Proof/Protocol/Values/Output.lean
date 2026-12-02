-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Final
import Kernels.TmlFa4Fwd.Proof.Lib.Geom
public import Lemmas.Kernel.Goals
public import Kernels.TmlFa4Fwd.Assumptions
import Lemmas.Kernel.Memory
import Lemmas.Hw.Step.ReadSource
import Lemmas.Hw.Tcgen05.MemFloat

public section

/-! # The result of a complete execution from the values of its output writes

The kernel's result (`Post`) from three facts of a complete execution:

* `OutputValues`: every write covering a byte of a valid row's O element carries that byte of the
  row's attention;
* `LseValues`: every write covering a byte of a valid row's LSE word carries that byte of the
  row's log-sum-exp;
* `OutputFrame`: every such byte is written, and no other global byte is (`written_o`,
  `written_lse`, `frame`).

The writers of a byte agree, so the final byte is theirs (`ByteWritten.in_final`), and the
other global bytes keep their launch content (`post_of_frame`).

Ported from the old `Protocol/Values/Post.lean`. The old `o_written`/`lse_written`/`global_write`
came from the output and correction warps' machines; here they are the premise `OutputFrame`
(see the WP9 status for the `Iface` fields that discharge it). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX

noncomputable section

/-- **The values of the O writes**: a write covering a byte of a valid row's O element carries
that byte of the row's attention. -/
@[expose] def OutputValues (p : Params) (X : Execution) : Prop :=
  ∀ b < p.batch, ∀ h < p.heads, ∀ row < p.qLength b, ∀ d < 128, ∀ k < 4,
    ∀ w a bytes, X.MemWrites w a bytes → a.Covers ((p.oLoc (p.qOffset b + row) h d).at k) →
      wbyte a bytes ((p.oLoc (p.qOffset b + row) h d).at k) =
        some ((Value.float .f32 (attention p b h row d)).byteAt k)

/-- **The values of the LSE writes**: a write covering a byte of a valid row's LSE word carries
that byte of the row's log-sum-exp. -/
@[expose] def LseValues (p : Params) (X : Execution) : Prop :=
  ∀ b < p.batch, ∀ h < p.heads, ∀ row < p.qLength b, ∀ k < 4,
    ∀ w a bytes, X.MemWrites w a bytes → a.Covers ((p.lseLoc (p.qOffset b + row) h).at k) →
      wbyte a bytes ((p.lseLoc (p.qOffset b + row) h).at k) =
        some ((Value.float .f32 (lse p b h row)).byteAt k)

/-- **The global writes of an execution**: every byte of a valid row's O element and LSE word is
written, and every written global byte is in the O region or an LSE word. -/
structure OutputFrame (p : Params) (X : Execution) : Prop where
  written_o : ∀ b < p.batch, ∀ h < p.heads, ∀ row < p.qLength b, ∀ d < 128, ∀ k < 4,
    ∃ w a bytes, X.MemWrites w a bytes ∧ a.Covers ((p.oLoc (p.qOffset b + row) h d).at k)
  written_lse : ∀ b < p.batch, ∀ h < p.heads, ∀ row < p.qLength b, ∀ k < 4,
    ∃ w a bytes, X.MemWrites w a bytes ∧ a.Covers ((p.lseLoc (p.qOffset b + row) h).at k)
  frame : ∀ {w a bytes} {l : Loc}, X.MemWrites w a bytes → a.Covers l → l.space = .global →
    p.oRegion.Contains l ∨ ∃ q < p.totalQ, ∃ h < p.heads, ∃ k < 4, l = (p.lseLoc q h).at k

/-- **The values of the final staging writes** (`Values/Pv.lean`): a correction lane's write of
stage `st`'s staging word of column `d`, for a valid row of its CTA's tile, holds the row's
attention. -/
@[expose] def FinalVals (p : Params) (L : Launch) (X : Execution) (T : Iface.TileMap) : Prop :=
  ∀ {g k e} {a : Acc} {bs : List Byte} {st d : Nat} {t : Iface.Tile}, g < L.threads →
    Iface.IsCorr L g → Iface.At X g k e → e.kind = .wr a bs →
    a.loc = Iface.stageLoc L (Iface.cta L g) st (Iface.row L g) d 0 → st < 2 → d < 128 →
    T (Iface.cta L g) = some t → t.Valid p st (Iface.row L g) →
    bs = (Value.float .f32 (attention p t.batch t.head (t.rowOf st (Iface.row L g)) d)).toBytes

/-- A completed byte has a writer, and every covering writer agrees with its value. -/
@[expose] def ByteWritten (X : Execution) (loc : Loc) (value : Byte) : Prop :=
  (∃ w a bytes, X.MemWrites w a bytes ∧ a.Covers loc) ∧
    ∀ w a bytes, X.MemWrites w a bytes → a.Covers loc → wbyte a bytes loc = some value

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {out : FinalMem}

theorem ByteWritten.in_final (hX : Consistent L kernel Assumptions.all m X)
    (hf : IsFinal L m X out) {loc : Loc} {value : Byte} (h : ByteWritten X loc value) :
    out loc = some (some value) := by
  obtain ⟨ws, hws⟩ := Step.writers_finite hX
  obtain ⟨⟨w, a, bs, hw, hc⟩, hv⟩ := h
  exact hf.of_agree (fun w a b hw _ => hws w a b hw) hw hc hv

/-- **The result of a complete execution**, from the values of its output writes and its global
write frame. -/
theorem post_of_frame (hX : Consistent L kernel Assumptions.all m X) (hf : IsFinal L m X out)
    (hO : OutputValues p X) (hL : LseValues p X) (hF : OutputFrame p X) : Post p m out := by
  refine ⟨fun b hb h hh row hr => ⟨fun d hd => ?_, ?_⟩, fun l hg hno hnl => ?_⟩
  · exact memFloat_float fun k hk => ByteWritten.in_final hX hf
      ⟨hF.written_o b hb h hh row hr d hd k hk, hO b hb h hh row hr d hd k hk⟩
  · exact memFloat_float fun k hk => ByteWritten.in_final hX hf
      ⟨hF.written_lse b hb h hh row hr k hk, hL b hb h hh row hr k hk⟩
  · refine hf.unwritten fun w a bs hw hc => ?_
    rcases hF.frame hw hc hg with h | ⟨q, hq, h, hh, k, hk, rfl⟩
    · exact hno h
    · exact hnl q hq h hh k hk rfl

/-- A row of the packed queries is of one request. -/
theorem packed_row_inj (hp : Pre p L m) {b b' row row' : Nat} (hb : b < p.batch)
    (hb' : b' < p.batch) (hr : row < p.qLength b) (hr' : row' < p.qLength b')
    (he : p.qOffset b + row = p.qOffset b' + row') : b = b' ∧ row = row' := by
  have below : ∀ {x y z : Nat}, x < y → y < p.batch → z < p.qLength x →
      p.qOffset x + z < p.qOffset y := by
    intro x y z hxy hy hz
    have := hp.qOffset_mono (show x + 1 ≤ y from hxy) (by omega)
    unfold Params.qLength at hz
    omega
  rcases Nat.lt_trichotomy b b' with h | rfl | h
  · have := below h hb' hr
    omega
  · exact ⟨rfl, by omega⟩
  · have := below h hb hr'
    omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values
