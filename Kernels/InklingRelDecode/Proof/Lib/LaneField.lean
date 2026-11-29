-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.RawArith
public import Lemmas.Flow.Arith32Word
public import Kernels.InklingRelDecode.Proof.Iface.LateValues
public import Lemmas.Kernel.PostEvent
public import Lemmas.Kernel.Memory
import Lemmas.Flow.Final

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof Arith32

/-- Softmax and epilogue shift the received warp word by 21 before masking its lane field. -/
theorem shift_lane_word (v : Value) :
    .bits 32 (shl (v.regBits.getD 0) 21) = b32 ((word v).toNat * 2097152 % 2^32) := by
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  change (truncBits 32 (word v <<< 21)).toNat = _
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The mask keeps bits 21 and 22 of the shifted word. -/
theorem and_lane (m : Nat) :
    (m * 2097152 % 4294967296 &&& 6291456) % 4294967296 = m % 4 * 2097152 := by
  have h1 : m * 2097152 % 4294967296 = (m % 2048) <<< 21 := by
    rw [Nat.shiftLeft_eq]
    omega
  have h2 : (6291456 : Nat) = 3 <<< 21 := by rw [Nat.shiftLeft_eq]
  have h3 : (m % 2048) &&& 3 = m % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod (m % 2048) 2
    norm_num at this
    rw [this]
  rw [h1,h2,← Nat.shiftLeft_and_distrib,h3,Nat.shiftLeft_eq]
  have := Nat.mod_lt m (by decide : 0 < 4)
  norm_num
  omega

/-- The mask instruction shared by the broadcasts at PCs 1261 and 2603.
Only these lane bits of the received value survive into the TMEM operand. -/
theorem lane_mask_step {L : Launch} {g pc dst src : Nat} {rs rs' : List Nat}
    (val : Nat → Value) (m : Nat)
    (hc : kernel.code[pc]? = some ⟨none,.int ⟨.and,.int .b 32,false,[some dst],
      [.reg src,.imm 6291456]⟩⟩) (hs : Assumptions.emuSites.contains pc = false)
    (hr : src ∈ rs) (srcVal : val src = b32 (m * 2097152 % 2^32))
    (dstVal : val dst = b32 (m % 4 * 2097152))
    (live : ∀ r ∈ rs', r = dst ∨ r ∈ rs) :
    SegU kernel Assumptions.all L g pc (factsFrom rs val) (pc+1) (factsFrom rs' val) := by
  apply scalarStepU hc rfl rfl hs (v := val dst) _ (fun _ => writeLive live)
  intro t u regs he
  have h := srcVal ▸ holds_mem regs (mem_factsFrom hr)
  have hb := readBits_regBits (L := L) (g := g) (w := 32) h (show _ = some (W _) from rfl)
  have imm : readBits L g t 32 (.imm 6291456) = .ok (W 6291456) := rfl
  simp only [execInt,DType.width,show ¬ (32 : Nat) = 1 by decide,↓reduceIte,hb,imm,
    pure,Except.pure,bind,Except.bind] at he
  rw [← Except.ok.inj he,dstVal]
  apply congrArg (fun v => PTX.next (setReg t dst v))
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits,W,BitVec.toNat_and,BitVec.toNat_ofNat]
  have hm := and_lane m
  have hbound : (m * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  norm_num only [Nat.reducePow, Nat.reduceMod] at *
  have small : m * 2097152 % 4294967296 < 18446744073709551616 := by omega
  simp only [Nat.mod_eq_of_lt small,Nat.mod_mod]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The word arithmetic of the exact pieces of the lane-field address

The evaluator's forms of the mask and of the sum of two small words, as the words the control table
holds. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof Arith32

theorem mask_bits (n : Nat) :
    Value.bits 32 (truncBits 32 (BitVec.ofNat 64 (n * 2 ^ 21 % 2 ^ 32)) &&&
      truncBits 32 (BitVec.ofInt 64 6291456)) = b32 (n % 4 * 2 ^ 21) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h := and_lane n
  have h1 : (BitVec.ofInt 64 6291456).toNat = 6291456 := by decide
  simp only [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, h1]
  have e1 : n * 2 ^ 21 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = n * 2097152 % 4294967296 := by
    omega
  have e2 : 6291456 % 2 ^ 32 % 2 ^ 64 = 6291456 := by norm_num
  have hb : (n * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  rw [e1, e2]
  omega

theorem sum_bits (a b : Nat) :
    Value.bits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
      truncBits 32 (BitVec.ofNat 64 b)))
      = b32 ((a + b) % 2 ^ 32) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The state before the last event of a run is a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

variable {L : Launch} {g : Nat}

/-- The state before an event is a state of the lane. -/
theorem lane_pre {X : Execution} {k : Nat} {e : Event} {t : TState}
    (hk : (X.tr g)[k]? = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t)) :
    ∃ s, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some t) := by
  rw [List.take_add_one, hk, Option.toList_some] at hr
  obtain ⟨u, s, hu, hus, hes⟩ := Run.unsnoc _ e hr
  exact ⟨s, ⟨k, u, hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # An event of a consistent execution fires from a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

variable {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

/-- **An event that does not end the thread fires from a state of the lane.** -/
theorem lane_of_event (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hne : ¬ Ends e) :
    ∃ s u, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some u) := by
  have hg := Frame.lt_of_get hX he
  have hk : (X.tr g)[k]? = some e := he
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hsplit : (X.tr g).take (k + 1) ++ (X.tr g).drop (k + 1) = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o1, h1⟩ := Run.prefix hr
  cases o1 with
  | none =>
    obtain ⟨e', hl, hend⟩ := Run.ended_last h1
    have : e' = e := by
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega)] at hl
      simp only [List.getElem?_take, Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceIte] at hl
      exact Option.some.inj (hl.symm.trans hk)
    subst this
    exact absurd hend hne
  | some u =>
    rw [List.take_add_one, hk, Option.toList_some] at h1
    obtain ⟨u0, s, hu, hus, hes⟩ := Run.unsnoc _ e h1
    exact ⟨s, u, ⟨k, u0, by simpa using hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
