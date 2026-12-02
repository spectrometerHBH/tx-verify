-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.CodeCert
import Lemmas.V5.Cert.SymExec

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantChunkV5
open PTX PTX.V5 PTX.V5.Cert
open Numeric.Dequant

/-- The registers of one chunk, grouped by their role in the local instruction sequence. -/
structure ChunkRegs where
  predicate : Nat
  duplicate : Nat
  scaleLo : Nat
  selected : Nat
  pairs : Nat
  address : Nat
  packHi : Nat
  chunk : Nat

namespace ChunkRegs

/-- The selector and the four raw halfwords precede the temporary registers, except that the
duplicate scale byte occupies the register immediately before the halfwords. -/
abbrev ordered (r : ChunkRegs) : Prop :=
  r.predicate < r.duplicate ∧ r.duplicate + 4 < r.scaleLo ∧ r.scaleLo + 1 < r.selected ∧
    r.selected < r.pairs ∧ r.pairs + 9 < r.packHi ∧ r.packHi + 1 < r.chunk ∧
    r.selected < r.address ∧ r.address < r.packHi ∧
    (r.address < r.pairs ∨ r.pairs + 8 < r.address)

abbrev scale (r : ChunkRegs) : Nat := r.pairs + 2
abbrev packLo (r : ChunkRegs) : Nat := r.packHi + 1
abbrev derivedAddress (r : ChunkRegs) : Nat := r.pairs + 9

/-- The fixed address add before the final pack on chunks after the first. -/
abbrev addAddress (r : ChunkRegs) (off : Int) : IntInstr :=
  ⟨.add, .int .s 32, false, [some r.derivedAddress], [.reg r.address, .imm off]⟩

/-- The certified instructions for the scale broadcast, four widened products, and final pack. -/
@[expose]
def ops (r : ChunkRegs) (off : Option Int) : List Op :=
  [.int (selScale r.predicate (r.scaleLo + 1) r.scaleLo r.selected),
    .int (dupScale r.selected r.duplicate),
    .cvt (pairCvt .ue8m0 r.duplicate r.scale),
    .cvt (pairCvt .e4m3 (r.duplicate + 1) (r.pairs + 1)),
    .float (pairMul (r.pairs + 1) r.scale r.pairs),
    .cvt (pairCvt .e4m3 (r.duplicate + 2) (r.pairs + 4)),
    .float (pairMul (r.pairs + 4) r.scale (r.pairs + 3)),
    .cvt (pairCvt .e4m3 (r.duplicate + 3) (r.pairs + 6)),
    .float (pairMul (r.pairs + 6) r.scale (r.pairs + 5)),
    .cvt (pairCvt .e4m3 (r.duplicate + 4) (r.pairs + 8)),
    .float (pairMul (r.pairs + 8) r.scale (r.pairs + 7)),
    .move (packChunk 64 (r.pairs + 5) (r.pairs + 7) r.packHi),
    .move (packChunk 64 r.pairs (r.pairs + 3) r.packLo)] ++
    (off.toList.map fun n => .int (r.addAddress n)) ++
    [.move (packChunk 128 r.packLo r.packHi r.chunk)]

@[expose]
def path (r : ChunkRegs) (pc : Nat) (off : Option Int) : List (Nat × Instr) :=
  (r.ops off).zipIdx pc |>.map fun (op, p) => (p, ⟨none, op⟩)

end ChunkRegs

/-- The value of a halfword containing the two E4M3 bytes of one product. -/
@[expose]
def rawHalf (w k : Nat) : Value := bits16 (byteAt w (2 * k) + 256 * byteAt w (2 * k + 1))

private theorem widen_half {L : Launch} {g d a w k : Nat} {t : TState}
    (hp : 2696 ≤ t.pc) (hk : k < 4) (hraw : ∀ i < 8, byteAt w i ≠ 127 ∧ byteAt w i ≠ 255)
    (hr : t.regs a = some (rawHalf w k)) :
    execLocalA Assumptions.all L g t (.cvt (pairCvt .e4m3 a d)) =
      .ok (PTX.next (setReg t d
        (.pair (e4m3Widened (byteAt w (2 * k))) (e4m3Widened (byteAt w (2 * k + 1)))))) :=
  execLocalA_e4m3 hp hr (byteAt_lt _ _) (byteAt_lt _ _)
    (hraw _ (by omega)).1 (hraw _ (by omega)).2
    (hraw _ (by omega)).1 (hraw _ (by omega)).2

private theorem add_address {L : Launch} {g : Nat} {r : ChunkRegs} {off : Int}
    {t : TState} {x : BitVec 64} (hp : 2696 ≤ t.pc)
    (hr : t.regs r.address = some (.bits 32 x)) :
    execLocalA Assumptions.all L g t (.int (r.addAddress off)) =
      .ok (PTX.next (setReg t r.derivedAddress
        (.bits 32 (truncBits 32 (truncBits 32 x + truncBits 32 (BitVec.ofInt 64 off)))))) := by
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  change execInt L g t (r.addAddress off) = _
  simp only [execInt, readBits, readReg, readValue, DType.width, hr,
    bind, Except.bind, pure, Except.pure]

local macro "read_chunk_reg" : tactic =>
  `(tactic| (simp only [PTX.next, setReg, Function.update_apply, ChunkRegs.scale,
               ChunkRegs.packLo, ChunkRegs.derivedAddress, Nat.add_zero, Nat.add_assoc,
               Nat.reduceAdd]
             all_goals repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl]
             all_goals first | assumption | rfl))

private theorem chunk_prefix {L : Launch} {g pc : Nat} {t : TState} (r : ChunkRegs)
    (hp : t.pc = pc) (hlo : 2696 ≤ pc)
    (hf : t.fault = none) (hord : r.ordered)
    {pick : Bool} {w lo hi : Nat}
    (hraw : ∀ i < 8, byteAt w i ≠ 127 ∧ byteAt w i ≠ 255)
    (hl : lo < 255) (hh : hi < 255)
    (hpred : t.regs r.predicate = some (.pred pick))
    (hloReg : t.regs r.scaleLo = some (bits16 lo))
    (hhiReg : t.regs (r.scaleLo + 1) = some (bits16 hi))
    (hhalf : ∀ k < 4, t.regs (r.duplicate + 1 + k) = some (rawHalf w k)) :
    let scale := if pick then hi else lo
    ∃ u, execPath Assumptions.all L g ((r.path pc none).take 13) t = some u ∧
      u.pc = pc + 13 ∧ u.sub = t.sub ∧ u.acc = t.acc ∧ u.fault = none ∧
      u.regs r.packLo = some (joinValue (dequantPair w scale 0) (dequantPair w scale 1)) ∧
      u.regs r.packHi = some (joinValue (dequantPair w scale 2) (dequantPair w scale 3)) ∧
      u.regs r.address = t.regs r.address := by
  have hp' : 2696 ≤ t.pc := hp.symm ▸ hlo
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩ := hord
  have h0 := hhalf 0 (by decide)
  have h1 := hhalf 1 (by decide)
  have h2 := hhalf 2 (by decide)
  have h3 := hhalf 3 (by decide)
  let scale := if pick then hi else lo
  have hs : scale < 255 := by unfold scale; split <;> assumption
  refine ⟨?u, ?h, ?hout⟩
  case h =>
    refine execPath_step hp (execInstr_unguarded hf rfl
      (execLocalA_selScale hp' hpred hhiReg hloReg)) ?_
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_dupScale (by simp [PTX.next, setReg]; omega) (a := scale) ?_ (by omega))) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_ue8m0 (by simp [PTX.next, setReg]; omega) ?_ hs)) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (widen_half (by simp [PTX.next, setReg]; omega) (k := 0) (by decide) hraw ?_)) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_pairMul (by simp [PTX.next, setReg]; omega)
        (x := byteAt w 0) (y := byteAt w 1) (scale := scale) ?_ ?_)) ?_
    · read_chunk_reg
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (widen_half (by simp [PTX.next, setReg]; omega) (k := 1) (by decide) hraw ?_)) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_pairMul (by simp [PTX.next, setReg]; omega)
        (x := byteAt w 2) (y := byteAt w 3) (scale := scale) ?_ ?_)) ?_
    · read_chunk_reg
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (widen_half (by simp [PTX.next, setReg]; omega) (k := 2) (by decide) hraw ?_)) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_pairMul (by simp [PTX.next, setReg]; omega)
        (x := byteAt w 4) (y := byteAt w 5) (scale := scale) ?_ ?_)) ?_
    · read_chunk_reg
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (widen_half (by simp [PTX.next, setReg]; omega) (k := 3) (by decide) hraw ?_)) ?_
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_pairMul (by simp [PTX.next, setReg]; omega)
        (x := byteAt w 6) (y := byteAt w 7) (scale := scale) ?_ ?_)) ?_
    · read_chunk_reg
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_packChunk (by simp [PTX.next, setReg]; omega) (.inl rfl)
        (lo := dequantPair w scale 2) (hi := dequantPair w scale 3) ?_ ?_ rfl rfl)) ?_
    · read_chunk_reg
    · read_chunk_reg
    refine execPath_step (by simp [PTX.next, setReg, hp]) (execInstr_unguarded hf rfl
      (execLocalA_packChunk (by simp [PTX.next, setReg]; omega) (.inl rfl)
        (lo := dequantPair w scale 0) (hi := dequantPair w scale 1) ?_ ?_ rfl rfl)) ?_
    · read_chunk_reg
    · read_chunk_reg
    · exact execPath_nil _ _ _ _
  case hout =>
    refine ⟨by simp [PTX.next, setReg, hp], rfl, rfl, hf, ?_, ?_, ?_⟩
    all_goals read_chunk_reg

/-- Execute the certified arithmetic and packing path with the exact scale and raw bytes.
The optional address instruction uses the original base register. -/
theorem run_chunk {L : Launch} {g pc : Nat} {t : TState} (r : ChunkRegs) (off : Option Int)
    (hc : checkCodeTable kernel (r.path pc off)) (hp : t.pc = pc) (hlo : 2696 ≤ pc)
    (hf : t.fault = none) (hord : r.ordered)
    {pick : Bool} {w lo hi : Nat} {addr : BitVec 64}
    (hraw : ∀ i < 8, byteAt w i ≠ 127 ∧ byteAt w i ≠ 255)
    (hl : lo < 255) (hh : hi < 255)
    (hpred : t.regs r.predicate = some (.pred pick))
    (hloReg : t.regs r.scaleLo = some (bits16 lo))
    (hhiReg : t.regs (r.scaleLo + 1) = some (bits16 hi))
    (hhalf : ∀ k < 4, t.regs (r.duplicate + 1 + k) = some (rawHalf w k))
    (haddr : t.regs r.address = some (.bits 32 addr)) :
    ∃ u, Core.run kernel Assumptions.all L g (14 + off.toList.length) t = some u ∧
      u.pc = pc + (14 + off.toList.length) ∧ u.sub = t.sub ∧ u.acc = t.acc ∧
      u.fault = none ∧ u.regs r.chunk = some (dequantChunk w (if pick then hi else lo)) ∧
      (match off with
      | none => u.regs r.address = t.regs r.address
      | some n => u.regs r.derivedAddress =
        some (.bits 32 (truncBits 32 (truncBits 32 addr + truncBits 32 (BitVec.ofInt 64 n))))) := by
  let scale := if pick then hi else lo
  obtain ⟨v, hv, hpc, hsub, hacc, hvf, hlow, hhigh, ha⟩ :=
    chunk_prefix (L := L) (g := g) r hp hlo hf hord hraw hl hh hpred hloReg hhiReg hhalf
  have hland : 2696 ≤ v.pc := by omega
  have haddr' := ha.trans haddr
  have hchunk {state : TState} (hs : 2696 ≤ state.pc)
      (hl : state.regs r.packLo =
        some (joinValue (dequantPair w scale 0) (dequantPair w scale 1)))
      (hh : state.regs r.packHi =
        some (joinValue (dequantPair w scale 2) (dequantPair w scale 3))) :
      execLocalA Assumptions.all L g state (.move (packChunk 128 r.packLo r.packHi r.chunk)) =
        .ok (PTX.next (setReg state r.chunk (dequantChunk w scale))) :=
    execLocalA_packChunk hs (.inr rfl) hl hh rfl rfl
  obtain ⟨_, _, _, _, hpack, hdst, _, haddrLt, _⟩ := hord
  cases off with
  | none =>
    have he :
        execPath Assumptions.all L g [(pc + 13, ⟨none, .move
          (packChunk 128 r.packLo r.packHi r.chunk)⟩)] v =
        some (PTX.next (setReg v r.chunk (dequantChunk w scale))) :=
      execPath_step hpc (execInstr_unguarded hvf rfl (hchunk hland hlow hhigh))
        (execPath_nil _ _ _ _)
    have hsplit : r.path pc none = (r.path pc none).take 13 ++
        [(pc + 13, ⟨none, .move (packChunk 128 r.packLo r.packHi r.chunk)⟩)] := rfl
    have hr := runPath_generic hc (by rw [hsplit, execPath_append, hv]; exact he)
    exact ⟨_, hr, by simp [PTX.next, setReg, hpc], hsub, hacc, hvf,
      by simp [PTX.next, setReg, scale], by
        simpa [PTX.next, setReg, Function.update,
          show r.address ≠ r.chunk by omega] using ha⟩
  | some n =>
    let v' := PTX.next (setReg v r.derivedAddress
      (.bits 32 (truncBits 32 (truncBits 32 addr + truncBits 32 (BitVec.ofInt 64 n)))))
    have hlocal : execLocalA Assumptions.all L g v (.int (r.addAddress n)) = .ok v' :=
      add_address (r := r) hland haddr'
    have hlow' : v'.regs r.packLo = some
        (joinValue (dequantPair w scale 0) (dequantPair w scale 1)) := by
      simpa [v', PTX.next, setReg, Function.update, ChunkRegs.packLo, ChunkRegs.derivedAddress,
        show r.packHi ≠ r.pairs + 8 by omega] using hlow
    have hhigh' : v'.regs r.packHi = some
        (joinValue (dequantPair w scale 2) (dequantPair w scale 3)) := by
      simpa [v', PTX.next, setReg, Function.update, ChunkRegs.derivedAddress,
        show r.packHi ≠ r.pairs + 9 by omega] using hhigh
    have he : execPath Assumptions.all L g
        [(pc + 13, ⟨none, .int (r.addAddress n)⟩),
          (pc + 14, ⟨none, .move (packChunk 128 r.packLo r.packHi r.chunk)⟩)] v =
        some (PTX.next (setReg v' r.chunk (dequantChunk w scale))) := by
      refine execPath_step hpc (execInstr_unguarded hvf rfl hlocal) ?_
      exact execPath_step (by simp [v', PTX.next, setReg, hpc])
        (execInstr_unguarded hvf rfl (hchunk (by simp [v', PTX.next, setReg]; omega) hlow' hhigh'))
        (execPath_nil _ _ _ _)
    have hsplit : r.path pc (some n) = (r.path pc none).take 13 ++
        [(pc + 13, ⟨none, .int (r.addAddress n)⟩),
          (pc + 14, ⟨none, .move (packChunk 128 r.packLo r.packHi r.chunk)⟩)] := rfl
    have hr := runPath_generic hc (by rw [hsplit, execPath_append, hv]; exact he)
    exact ⟨_, hr, by simp [v', PTX.next, setReg, hpc], hsub, hacc, hvf,
      by simp [PTX.next, setReg, scale], by
        simp [v', PTX.next, setReg, Function.update, ChunkRegs.derivedAddress,
          show r.pairs + 9 ≠ r.chunk by omega]⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantChunkV5
