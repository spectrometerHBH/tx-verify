-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Cert.SymExec

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantScaleV5
open PTX PTX.V5 PTX.V5.Cert
open Numeric.Dequant

/-- The two instructions that move one byte from a scale word to a halfword register. -/
structure ByteMove where
  source : Nat
  temporary : Nat
  target : Nat
  byte : Nat

abbrev ByteMove.permute (m : ByteMove) : IntInstr :=
  ⟨.prmt none, .int .b 32, false, [some m.temporary],
    [.reg m.source, .imm 0, .imm (30576 + m.byte)]⟩

abbrev ByteMove.narrow (m : ByteMove) : CvtInstr :=
  { dst := .int .u 16, src := .int .u 32, d := m.target, srcs := [.reg m.temporary] }

@[expose]
def writes : List (ByteMove × Nat) → List Nat
  | [] => []
  | (m, _) :: rest => m.temporary :: m.target :: writes rest

@[expose]
def path : Nat → List ByteMove → List (Nat × Instr)
  | _, [] => []
  | pc, m :: rest =>
    (pc, ⟨none, .int m.permute⟩) :: (pc + 1, ⟨none, .cvt m.narrow⟩) :: path (pc + 2) rest

private theorem permute_byte {w k : Nat} (hw : w < 2 ^ 32) (hk : k < 4) :
    prmtBits none w 0 (30576 + k) = byteAt w k := by
  have hb : w / 2 ^ 56 % 256 = 0 := by
    rw [Nat.div_eq_of_lt (by omega)]
  simp only [prmtBits, byteAt]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [zero_mul, zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv,
      Nat.reduceMod, Nat.div_one, pow_zero, pow_one] <;>
    norm_num [hb] <;> omega

private theorem permute_step {L : Launch} {g w : Nat} {t : TState} (m : ByteMove)
    (hp : 2696 ≤ t.pc) (hw : w < 2 ^ 32) (hk : m.byte < 4)
    (hr : t.regs m.source = some (.bits 32 (BitVec.ofNat 64 w))) :
    execLocalA Assumptions.all L g t (.int m.permute) =
      .ok (PTX.next (setReg t m.temporary (.bits 32 (BitVec.ofNat 64 (byteAt w m.byte))))) := by
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  change execInt L g t m.permute = _
  have hn : (truncBits 32 (BitVec.ofNat 64 w)).toNat = w := by
    have hw' : w < 18446744073709551616 := by omega
    have hw32 : w < 4294967296 := hw
    simp [truncBits, Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt hw32]
  have hs : (truncBits 32 (BitVec.ofInt 64 (30576 + (m.byte : Int)))).toNat = 30576 + m.byte := by
    have h : 30576 + m.byte < 4294967296 := by omega
    have h' : 30576 + m.byte < 18446744073709551616 := by omega
    have hc : (30576 : Int) + m.byte = ((30576 + m.byte : Nat) : Int) := by omega
    rw [hc, BitVec.ofInt_natCast]
    simp [truncBits, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']
  simp only [execInt, intResult, readBits, readReg, hr, bind, Except.bind,
    pure, Except.pure, hn, hs]
  rw [show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide, permute_byte hw hk]
  rfl

private theorem narrow_step {L : Launch} {g b : Nat} {t : TState} (m : ByteMove)
    (hp : 2696 ≤ t.pc) (hb : b < 256)
    (hr : t.regs m.temporary = some (.bits 32 (BitVec.ofNat 64 b))) :
    execLocalA Assumptions.all L g t (.cvt m.narrow) =
      .ok (PTX.next (setReg t m.target (bits16 b))) := by
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  change execCvt L g t m.narrow = _
  have h16 : b < 65536 := by omega
  have h32 : b < 4294967296 := by omega
  have h64 : b < 18446744073709551616 := by omega
  simp [execCvt, readValue, readBits, readReg, hr, bind, Except.bind, pure, Except.pure, bits16,
    truncBits, Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]

/-- Exact byte extraction over a certified sequence. The word registers are outside the write
set and the two destinations of each operation are distinct from all other destinations. -/
theorem exec_bytes {L : Launch} {g pc : Nat} {t : TState} {ms : List (ByteMove × Nat)}
    (hp : t.pc = pc) (hlo : 2696 ≤ pc) (hf : t.fault = none)
    (hnd : (writes ms).Nodup)
    (hdata : ∀ m w, (m, w) ∈ ms →
      m.byte < 4 ∧ w < 2 ^ 32 ∧ m.source ∉ writes ms ∧
        t.regs m.source = some (.bits 32 (BitVec.ofNat 64 w))) :
    ∃ u, execPath Assumptions.all L g (path pc (ms.map Prod.fst)) t = some u ∧
      u.pc = pc + 2 * ms.length ∧ u.sub = t.sub ∧ u.acc = t.acc ∧ u.fault = none ∧
      (∀ m w, (m, w) ∈ ms → u.regs m.target = some (bits16 (byteAt w m.byte))) ∧
      (∀ r, r ∉ writes ms → u.regs r = t.regs r) := by
  induction ms generalizing t pc with
  | nil =>
    exact ⟨t, rfl, by simpa, rfl, rfl, hf, by simp, fun _ _ => rfl⟩
  | cons mw rest ih =>
    obtain ⟨m, w⟩ := mw
    obtain ⟨hk, hw, -, hread⟩ := hdata m w (by simp)
    let t1 := PTX.next (setReg t m.temporary (.bits 32 (BitVec.ofNat 64 (byteAt w m.byte))))
    let t2 := PTX.next (setReg t1 m.target (bits16 (byteAt w m.byte)))
    have h1 : t1.pc = pc + 1 := by simp [t1, PTX.next, setReg, hp]
    have h2 : t2.pc = pc + 2 := by simp [t2, t1, PTX.next, setReg, hp]
    have h1loc : execLocalA Assumptions.all L g t (.int m.permute) = .ok t1 :=
      permute_step m (hp.symm ▸ hlo) hw hk hread
    have h2loc : execLocalA Assumptions.all L g t1 (.cvt m.narrow) = .ok t2 :=
      narrow_step m (by omega) (byteAt_lt _ _) (by simp [t1, PTX.next, setReg])
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hframe (r : Nat) (ht : r ≠ m.target) (htmp : r ≠ m.temporary) :
        t2.regs r = t.regs r := by
      simp [t2, t1, PTX.next, setReg, Function.update, ht, htmp]
    obtain ⟨u, hu, hpc, hsub, hacc, huf, hout, htail⟩ :=
      ih h2 (by omega) hf hnd2.2 (by
        intro n x hx
        obtain ⟨hb, hw, hn, hr⟩ := hdata n x (List.mem_cons_of_mem _ hx)
        simp only [writes, List.mem_cons, not_or] at hn
        exact ⟨hb, hw, hn.2.2, (hframe _ hn.2.1 hn.1).trans hr⟩)
    refine ⟨u, execPath_step hp (execInstr_unguarded hf rfl h1loc)
      (execPath_step h1 (execInstr_unguarded hf rfl h2loc) hu), ?_, hsub, hacc, huf, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro n x hx
      rcases List.mem_cons.mp hx with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [htail _ hnd2.1]
        simp [t2, PTX.next, setReg]
      · exact hout n x he
    · intro r hr
      simp only [writes, List.mem_cons, not_or] at hr
      exact (htail r hr.2.2).trans (hframe r hr.2.1 hr.1)

abbrev addressAdd (d : Nat) (a b : Opnd) : IntInstr :=
  ⟨.add, .int .s 32, false, [some d], [a, b]⟩

/-- The add after byte extraction preserves the vector cursor. -/
theorem address_step {L : Launch} {g d a : Nat} {b : Opnd} {t : TState} {x y : BitVec 64}
    (hp : 2696 ≤ t.pc) (hf : t.fault = none)
    (ha : t.regs a = some (.bits 32 x))
    (hl : (Op.int (addressAdd d (.reg a) b)).isLocal = true)
    (hb : readBits L g t 32 b = .ok y)
    (hv : ∃ z, readValue L g t 32 b = .ok (.bits 32 z)) :
    execInstr Assumptions.all L g ⟨none, .int (addressAdd d (.reg a) b)⟩ t =
      some (PTX.next (setReg t d (.bits 32 (truncBits 32 (truncBits 32 x + y))))) := by
  apply execInstr_unguarded hf hl
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  change execInt L g t (addressAdd d (.reg a) b) = _
  obtain ⟨z, hz⟩ := hv
  have ha' : readValue L g t 32 (.reg a) = .ok (.bits 32 x) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have haBits : readBits L g t 32 (.reg a) = .ok (truncBits 32 x) := by
    simp [readBits, readReg, ha, bind, Except.bind, pure, Except.pure]
  simp only [execInt, DType.width, ha', hz, haBits, hb, bind, Except.bind,
    pure, Except.pure]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantScaleV5
