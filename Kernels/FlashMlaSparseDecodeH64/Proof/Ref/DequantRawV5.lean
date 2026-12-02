-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.TypedRun
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
import Lemmas.V5.Cert.SymExec

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantRawV5
open PTX PTX.V5 PTX.V5.Cert
open Numeric.Dequant

abbrev narrow (d a : Nat) : Op :=
  .cvt { dst := .int .u 16, src := .int .u 64, d := d, srcs := [.reg a] }

abbrev shift (d a : Nat) (k : Int) : Op :=
  .int ⟨.shr, .int .u 64, false, [some d], [.reg a, .imm k]⟩

/-- Split a loaded word into four halfwords, using three shift registers. -/
@[expose]
def path (pc a d tmp : Nat) : List (Nat × Instr) :=
  [(pc, ⟨none, narrow d a⟩),
    (pc + 1, ⟨none, shift tmp a 16⟩),
    (pc + 2, ⟨none, narrow (d + 1) tmp⟩),
    (pc + 3, ⟨none, shift (tmp + 1) a 32⟩),
    (pc + 4, ⟨none, narrow (d + 2) (tmp + 1)⟩),
    (pc + 5, ⟨none, shift (tmp + 2) a 48⟩),
    (pc + 6, ⟨none, narrow (d + 3) (tmp + 2)⟩)]

private theorem narrow_step {L : Launch} {g d a w : Nat} {t : TState}
    (hp : 2696 ≤ t.pc) (hf : t.fault = none)
    (hr : t.regs a = some (.bits 64 (BitVec.ofNat 64 w))) :
    execInstr Assumptions.all L g ⟨none, narrow d a⟩ t =
      some (PTX.next (setReg t d (bits16 (w % 65536)))) := by
  apply execInstr_unguarded hf rfl
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  let c : CvtInstr := { dst := .int .u 16, src := .int .u 64, d := d, srcs := [.reg a] }
  change execCvt L g t c = _
  simp [c, execCvt, readBits, readReg, readValue, hr, bits16, truncBits, bind, Except.bind,
    pure, Except.pure]

private theorem shift_step {L : Launch} {g d a w k : Nat} {t : TState}
    (hp : 2696 ≤ t.pc) (hf : t.fault = none) (hw : w < 2 ^ 64) (hk : k < 64)
    (hr : t.regs a = some (.bits 64 (BitVec.ofNat 64 w))) :
    execInstr Assumptions.all L g ⟨none, shift d a k⟩ t =
      some (PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (w / 2 ^ k))))) := by
  apply execInstr_unguarded hf rfl
  rw [execLocalA_dequant hp rfl rfl rfl rfl]
  change execInt L g t ⟨.shr, .int .u 64, false, [some d], [.reg a, .imm k]⟩ = _
  have hk' : (truncBits 32 (BitVec.ofNat 64 k)).toNat = k := by
    simp [truncBits]
    omega
  simp [execInt, readBits, readReg, hr, DType.width, DType.kind?, pure, Except.pure,
    bind, Except.bind, hk', show ¬ 64 ≤ k by omega]
  congr 3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw' : w < 18446744073709551616 := hw
  simp [truncBits, Nat.mod_eq_of_lt hw',
    Nat.mod_eq_of_lt ((Nat.div_le_self w (2 ^ k)).trans_lt hw')]

private theorem halfword (w j : Nat) :
    bits16 (w / 2 ^ (16 * j) % 65536) =
      bits16 (byteAt w (2 * j) + 256 * byteAt w (2 * j + 1)) := by
  rw [← rawPairBits_eq w j]
  rfl

abbrev destinations (d tmp : Nat) : List Nat :=
  [d, d + 1, d + 2, d + 3, tmp, tmp + 1, tmp + 2]

/-- Check the raw input and halfword output types, and the block’s write footprint. -/
@[expose]
def splitCheck (pc a d tmp : Nat) : Bool :=
  checkTypedIdealGo [] [] pc [(a, .bits 64)] (destinations d tmp) (path pc a d tmp)
    [(d, .bits 16), (d + 1, .bits 16), (d + 2, .bits 16), (d + 3, .bits 16)]

private theorem split_core {L : Launch} {g pc a d tmp p : Nat} {ins : Instr} {s : TState}
    (hlo : 2696 ≤ pc) (hm : (p, ins) ∈ path pc a d tmp) (hp : s.pc = p) :
    execLocalA Assumptions.all L g s ins.op = execLocal L g s ins.op := by
  simp only [path, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with h | h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    rw [execLocalA_dequant (by omega) rfl rfl rfl rfl]
    rfl

/-- Execute the certified split and retain every register outside its seven destinations. -/
theorem run_split {L : Launch} {g pc a d tmp w : Nat} {t : TState}
    (hc : checkCodeTable kernel (path pc a d tmp)) (hcheck : splitCheck pc a d tmp = true)
    (hp : t.pc = pc) (hlo : 2696 ≤ pc)
    (hf : t.fault = none) (hw : w < 2 ^ 64) (hd : d + 3 < a) (ha : a < tmp)
    (hr : t.regs a = some (.bits 64 (BitVec.ofNat 64 w))) :
    ∃ u, Core.run kernel Assumptions.all L g 7 t = some u ∧ u.pc = pc + 7 ∧
      u.sub = t.sub ∧ u.acc = t.acc ∧ u.fault = none ∧
      (∀ j < 4, u.regs (d + j) =
        some (bits16 (byteAt w (2 * j) + 256 * byteAt w (2 * j + 1)))) ∧
      (∀ r, r ∉ [d, d + 1, d + 2, d + 3, tmp, tmp + 1, tmp + 2] → u.regs r = t.regs r) := by
  have hlo' : 2696 ≤ t.pc := hp.symm ▸ hlo
  have hraw : a ≠ d ∧ a ≠ d + 1 ∧ a ≠ d + 2 ∧ a ≠ tmp ∧ a ≠ tmp + 1 :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hrun : ∃ u, execPath Assumptions.all L g (path pc a d tmp) t = some u ∧
      u.sub = t.sub ∧ u.acc = t.acc ∧
      ∀ j < 4, u.regs (d + j) =
        some (bits16 (byteAt w (2 * j) + 256 * byteAt w (2 * j + 1))) := by
    refine ⟨?u, ?hexec, ?hend⟩
    case hexec =>
      refine execPath_step hp (narrow_step hlo' hf hr) ?_
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (shift_step (by simpa [PTX.next, setReg] using Nat.le_succ_of_le hlo') hf hw
          (by decide : 16 < 64) ?_) ?_
      · simpa [PTX.next, setReg, Function.update, hraw.1] using hr
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (narrow_step (w := w / 2 ^ 16) (by simp [PTX.next, setReg]; omega) hf ?_) ?_
      · simp [PTX.next, setReg]
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (shift_step (by simp [PTX.next, setReg]; omega) hf hw (by decide : 32 < 64) ?_) ?_
      · simpa [PTX.next, setReg, Function.update, hraw.1, hraw.2.1, hraw.2.2.2.1] using hr
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (narrow_step (w := w / 2 ^ 32) (by simp [PTX.next, setReg]; omega) hf ?_) ?_
      · simp [PTX.next, setReg]
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (shift_step (by simp [PTX.next, setReg]; omega) hf hw (by decide : 48 < 64) ?_) ?_
      · simpa [PTX.next, setReg, Function.update, hraw.1, hraw.2.1, hraw.2.2.1,
          hraw.2.2.2.1, hraw.2.2.2.2] using hr
      refine execPath_step (by simp [PTX.next, setReg, hp])
        (narrow_step (w := w / 2 ^ 48) (by simp [PTX.next, setReg]; omega) hf ?_) ?_
      · simp [PTX.next, setReg]
      · exact execPath_nil _ _ _ _
    case hend =>
      refine ⟨rfl, rfl, ?_⟩
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [PTX.next, setReg, Function.update_apply] <;> split_ifs <;>
        first
        | simpa only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.zero_add] using
            congrArg some (halfword w 0)
        | exact congrArg some (halfword w 1)
        | exact congrArg some (halfword w 2)
        | exact congrArg some (halfword w 3)
        | omega
  obtain ⟨u, he, hsub, hacc, hv⟩ := hrun
  have htyped : EnvTyped [(a, .bits 64)] t := by
    intro r tag hh
    simp only [List.lookup_cons, List.lookup_nil] at hh
    split at hh
    · rename_i h
      have hrEq := beq_iff_eq.mp h
      subst r
      cases hh
      exact ⟨_, hr, _, rfl⟩
    · cases hh
  obtain ⟨v, hrun, hpc, hf', _, hframe⟩ := runPath_typedIdealGo_sound hc hcheck
    (by simp) (by simp) (fun _ _ hm _ _ _ hp => split_core hlo hm hp) hp hf htyped
  have hExact := runPath_generic hc he
  rw [hExact] at hrun
  cases hrun
  exact ⟨u, hExact, hpc, hsub, hacc, hf', hv, hframe⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.DequantRawV5
