-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
public import Kernels.InklingRelDecode.Proof.Lib.WindowTrace
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg
public import Kernels.InklingRelDecode.Proof.Softmax.Data.DerivedProof
import Kernels.InklingRelDecode.Proof.Softmax.LateReciprocal

/-! ## Epilogue.Export.EpiRcp -/

section

public section

/-! # The epilogue's reciprocal chain

From the row sum `l` in register 1915 (the epilogue's entry, pc 2562) the epilogue sets the
predicate 178 (`l = 0`), fills the registers 2479 to 2510 with the zero pair and, unless the launch
has no block (the predicate 173), selects `l` or `1.0` and takes its reciprocal into
register 1761. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PhaseFacts (evAtB no_tau_evAt)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section
variable {L : Launch} {g : Nat} {X : Execution}

private def sKeep : List (Nat × Nat) := [(2562, 2846)]

private theorem keep_fwd : fwdOk sKeep [1915] = true := by decide +kernel
private theorem keep_ev : evKeep sKeep [1915] = true := by decide +kernel
private theorem keep_enter : enterOk sKeep 2562 = true := by decide +kernel
private theorem keep_pred : predOk 2562 [2561] = true := by decide +kernel
private theorem keep_zero : inS sKeep 0 = false := by decide +kernel
private theorem keep_out : evOut sKeep = true := by decide +kernel

/-- **The row sum stays in register 1915** from the epilogue's entry to its end. -/
theorem sum_kept {v : Value}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v) :
    ∀ t, Iface.LaneState L X g t → 2562 ≤ t.pc → t.pc ≤ 2846 → t.regs 1915 = some v := by
  intro t ht h1 h2
  refine win_ind (S := sKeep) (R := [1915]) (lo := 2562) (preds := [2561])
    (P := fun t => t.regs 1915 = some v) keep_fwd keep_ev keep_enter keep_pred
    keep_zero keep_out (fun t t' h hp => by rw [h 1915 (by simp)]; exact hp)
    (fun c w hc ht' _ hw => entry w (lane_tail hc ht') hw) t ht (by simp [inS, sKeep]; omega)

/-- **The state after the epilogue's wait** (pc 2566) carries the predicate 173 (`b`: the launch
has no block) and the zero register 1760. -/
@[expose] def EpiWait (L : Launch) (X : Execution) (g : Nat) (b : Bool) : Prop :=
  ∀ c, Iface.LaneState L X g c → c.pc = 2566 →
    c.regs 173 = some (.pred b) ∧ c.regs 1760 = some (b32 0)

private def sZ : List (Nat × Nat) := [(2566, 2600)]

private theorem z_noev : noEv sZ = true := by decide +kernel
private theorem z_enter : enterOk sZ 2566 = true := by decide +kernel
private theorem z_eventer : evEnterOk sZ 2566 = true := by decide +kernel
private theorem z_zero : inS sZ 0 = false := by decide +kernel
private theorem z_fwd : fwdAll 2567 = true := by decide +kernel
private theorem z_ev : evAtB kernel 2565 = true := by decide +kernel

private def zeroPair : Value := joinValue (b32 0) (b32 0)

private def zeroMove (j : Nat) : Op :=
  .move ⟨.scalar, .int .b 64, [some (2480 + j)], [.reg 2479]⟩

private theorem zeroMove_code (j : Fin 31) :
    kernel.code[2569 + j.val]? = some ⟨none, zeroMove j.val⟩ :=
  V5.Cert.shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun j : Fin 31 => 2569 + j.val) (ins := fun j => ⟨none, zeroMove j.val⟩)
    (by kernel_rfl) j

private theorem zeroCopies {w c : TState} {q b : Bool}
    (hw : w.pc = 2569) (hf : w.fault = none) (h173 : w.regs 173 = some (.pred b))
    (h178 : w.regs 178 = some (.pred q)) (hPair : w.regs 2479 = some zeroPair)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c) :
    ∀ n ≤ 31, 2569 + n ≤ c.pc → ∃ u, u.pc = 2569 + n ∧ u.fault = none ∧
      u.regs 173 = some (.pred b) ∧ u.regs 178 = some (.pred q) ∧
      (∀ m ≤ n, u.regs (2479 + m) = some zeroPair) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c := by
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨w, hw, hf, h173, h178, fun m hm => ?_, path⟩
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact hPair
  | succ n ih =>
    intro hn hc
    obtain ⟨u, hp, hfu, h173u, h178u, pairs, tail⟩ := ih (by omega) (by omega)
    have hmove : Tau kernel Assumptions.all L g u (next (setReg u (2480 + n) zeroPair)) := by
      refine V5.Core.out_tau hfu (hp ▸ zeroMove_code ⟨n, by omega⟩) rfl rfl ?_
      rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
      have hz : zeroPair.bytes = 8 := rfl
      simp [zeroMove, execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg,
        pairs 0 (by omega), hz, DType.width, bind, Except.bind, pure, Except.pure]
    rcases Relation.ReflTransGen.cases_head tail with rfl | ⟨v, huv, hvc⟩
    · omega
    · obtain rfl := V5.Core.tau_det huv hmove
      refine ⟨next (setReg u (2480 + n) zeroPair),
        by simp [next, setReg, hp, Nat.add_assoc], hfu, ?_, ?_, ?_, hvc⟩
      · have hne : 173 ≠ 2480 + n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using h173u
      · have hne : 178 ≠ 2480 + n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using h178u
      · intro m hm
        by_cases he : m = n + 1
        · have hd : 2479 + m = 2480 + n := by omega
          simp [next, setReg, hd]
        · have hne : 2479 + m ≠ 2480 + n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using pairs m (by omega)

private theorem initialZeroPack {w : TState}
    (hw : w.pc = 2567) (hf : w.fault = none) (hr : w.regs 1760 = some (b32 0)) :
    Tau kernel Assumptions.all L g w (next (setReg w 2479 zeroPair)) := by
  have hc : kernel.code[2567]? = some
      ⟨none, .move ⟨.pack, .int .b 64, [some 2479], [.reg 1760, .reg 1760]⟩⟩ :=
    code_at% 2567
  refine V5.Core.out_tau hf (hw ▸ hc) rfl rfl ?_
  rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
  have hz : (b32 0).bytes = 4 := rfl
  simp [zeroPair, execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg, hr,
    hz, DType.width, bind, Except.bind, pure, Except.pure]

private theorem floatWordZero :
    valFloat .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok 0 :=
  V5.Core.valFloat_z0

private theorem sum_zero {l : ℝ} :
    Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false (.float .f32 l)
      (.bits 32 (BitVec.ofNat 64 0))) = decide (l = 0) := by
  rw [Lib.setpE_fin (cmp := .eq) (Or.inr rfl) valFloat_float floatWordZero]
  simp [Ref.Vals.okPred, Assumption.erealCompare]

/-- The zero bits compare equal to zero. -/
theorem setp_zero_bits :
    Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false
      (.bits 32 (BitVec.ofNat 64 0)) (.bits 32 (BitVec.ofNat 64 0))) = true := by
  rw [Lib.setpE_fin (cmp := .eq) (Or.inr rfl) floatWordZero floatWordZero]
  simp [Ref.Vals.okPred, Assumption.erealCompare]

/-- **The zero pairs and the comparison**: at pc 2600 the registers 2479 to 2510 hold the zero pair
and the predicate 178 says whether the sum is zero. -/
theorem zero_pairs_any {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b) :
    ∀ c, Iface.LaneState L X g c → c.pc = 2600 → c.regs 173 = some (.pred b) ∧
      c.regs 178 = some (.pred (Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
        (.bits 32 (BitVec.ofNat 64 0))))) ∧
      ∀ m < 32, c.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro c hc hpc
  obtain ⟨w, hwl, hwpc, hp⟩ := back_entry (S := sZ) z_noev z_enter z_eventer z_zero hc
    (by simp [inS, sZ, hpc])
  obtain ⟨hw173, hw1760⟩ := wait w hwl hwpc
  rcases Relation.ReflTransGen.cases_head hp with h | ⟨w2, ht, hp2⟩
  · subst h
    omega
  obtain ⟨ins, hci, -, hk⟩ := win_cases ht
  rw [hwpc, (show kernel.code[2566]? = _ from (code_at% 2566))] at hci
  obtain rfl := (Option.some.inj hci).symm
  rcases hk with ⟨-, hpc2, hreg⟩ | ⟨-, hpc2, -⟩
  swap
  · exfalso
    have em : 2566 ∉ Assumptions.emuSites := by decide +kernel
    have h65 : w2.pc = 2565 := by simpa [succs, hwpc, em] using hpc2
    rcases Relation.ReflTransGen.cases_head hp2 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact no_tau_evAt (by rw [h65]; exact z_ev) hx
  have hw2 : w2.pc = 2567 := by omega
  have hl2 : Iface.LaneState L X g w2 := lane_tail hwl ht
  obtain ⟨x, hx, -⟩ : ∃ x, Tau kernel Assumptions.all L g w2 x ∧ True := by
    rcases Relation.ReflTransGen.cases_head hp2 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact ⟨x, hx, trivial⟩
  obtain ⟨-, -, hf2, -⟩ := win_cases hx
  have hsum := sum_kept entry w2 hl2 (by omega) (by omega)
  have zr : w2.regs 1760 = some (b32 0) := (hreg 1760).trans hw1760
  have hp0 := initialZeroPack (L := L) (g := g) hw2 hf2 zr
  rcases Relation.ReflTransGen.cases_head hp2 with rfl | ⟨a, hwa, hpath⟩
  · omega
  obtain rfl := V5.Core.tau_det hwa hp0
  have hpc' : (next (setReg w2 2479 zeroPair)).pc = 2568 := by simp [next, setReg, hw2]
  have hr : (next (setReg w2 2479 zeroPair)).regs 1915 = some v := hsum
  have cmp := Softmax.Export.sumCompare (L := L) (g := g) hpc' hr
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hz, htail⟩
  · omega
  have hf' : (next (setReg w2 2479 zeroPair)).fault = none := hf2
  cases hn : Ref.Vals.setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) with
  | error f =>
    have hbad := V5.Core.out_ub hf' (hpc' ▸ Ref.Epilogue.code_2568) rfl rfl
      (by simpa [hn, Except.map] using cmp)
    rw [show out kernel Assumptions.all L g _ = .tau z from hz] at hbad
    cases hbad
  | ok q =>
    have ht := V5.Core.out_tau hf' (hpc' ▸ Ref.Epilogue.code_2568) rfl rfl
      (by simpa [hn, Except.map] using cmp)
    obtain rfl := V5.Core.tau_det hz ht
    obtain ⟨u, hpU, _, h173, h178, pairs, tail⟩ := zeroCopies (L := L) (g := g) (q := q)
      (w := next (setReg (next (setReg w2 2479 zeroPair)) 178 (.pred q))) (c := c)
      (by simp [next, setReg, hw2]) hf2 ((hreg 173).trans hw173)
      (by simp [next, setReg]) (by simp [next, setReg]) htail 31 le_rfl (by omega)
    obtain rfl : u = c := tau_same z_fwd (by omega) tail (by omega)
    refine ⟨h173, ?_, fun m hm => pairs m (by omega)⟩
    exact h178

/-- **The zero pairs and the comparison** for a row sum that reads as a number. -/
theorem zero_pairs {l : ℝ} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b) :
    ∀ c, Iface.LaneState L X g c → c.pc = 2600 → c.regs 173 = some (.pred b) ∧
      c.regs 178 = some (.pred (decide (l = 0))) ∧
      ∀ m < 32, c.regs (2479 + m) = some (joinValue (b32 0) (b32 0)) := by
  intro c hc hpc
  obtain ⟨h1, h2, h3⟩ := zero_pairs_any entry wait c hc hpc
  exact ⟨h1, by rw [h2, sum_zero], h3⟩

private def sR : List (Nat × Nat) := [(2601, 2602)]

private theorem r_noev : noEv sR = true := by decide +kernel
private theorem r_enter : enterOk sR 2601 = true := by decide +kernel
private theorem r_eventer : evEnterOk sR 2601 = true := by decide +kernel
private theorem r_zero : inS sR 0 = false := by decide +kernel
private theorem r_pred : predOk 2601 [2600] = true := by decide +kernel
private theorem r_land : evLand 2601 = true := by decide +kernel

/-- **A state at pc 2603 has a block**: the launch is not the empty one (any row sum value). -/
theorem rcp_block {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → t.pc = 2603 → b = false := by
  intro t ht hpc
  obtain ⟨c, hc, hcpc, -⟩ := Softmax.Export.rcp_pred ht hpc
  obtain ⟨w1, hw1l, hw1pc, -⟩ := back_entry (S := sR) r_noev r_enter r_eventer r_zero hc
    (by simp [inS, sR, hcpc])
  obtain ⟨c0, hc0, hc0pc, hT0⟩ := tau_before r_pred r_land (by omega) hw1l hw1pc
  have hc0pc' : c0.pc = 2600 := by simpa using hc0pc
  obtain ⟨h173, -, -⟩ := zero_pairs_any entry wait c0 hc0 hc0pc'
  have hcode := (code_at% 2600)
  rw [← hc0pc'] at hcode
  rcases tau_guard hT0 hcode h173 with ⟨hg, -, -⟩ | ⟨-, -, hex⟩
  · simpa using hg
  · exfalso
    rcases localA_pc_emu hex with (h | h) | ⟨h, -⟩
    · simp [nextPc] at h
      omega
    · simp [BrxTarget] at h
    · omega

/-- **The reciprocal of the sum**: at pc 2603 the launch has a block and register 1761 holds the
reciprocal of the sum, or of `1.0` when the sum is zero. -/
theorem rcp_chain {l : ℝ} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (wait : EpiWait L X g b) :
    ∀ t, Iface.LaneState L X g t → t.pc = 2603 →
      b = false ∧ t.regs 1761 = some (.float .f32 (1 / if l = 0 then 1 else l)) := by
  intro t ht hpc
  obtain ⟨c, hc, hcpc, hT⟩ := Softmax.Export.rcp_pred ht hpc
  obtain ⟨w1, hw1l, hw1pc, hp1⟩ := back_entry (S := sR) r_noev r_enter r_eventer r_zero hc
    (by simp [inS, sR, hcpc])
  obtain ⟨c0, hc0, hc0pc, hT0⟩ := tau_before r_pred r_land (by omega) hw1l hw1pc
  have hc0pc' : c0.pc = 2600 := by simpa using hc0pc
  obtain ⟨h173, h178, -⟩ := zero_pairs entry wait c0 hc0 hc0pc'
  have hcode := (code_at% 2600)
  rw [← hc0pc'] at hcode
  rcases tau_guard hT0 hcode h173 with ⟨hg, hpc1, hreg⟩ | ⟨-, -, hex⟩
  swap
  · exfalso
    rcases localA_pc_emu hex with (h | h) | ⟨h, -⟩
    · simp [nextPc] at h
      omega
    · simp [BrxTarget] at h
    · omega
  have hb : b = false := by simpa using hg
  refine ⟨hb, ?_⟩
  have hsum := sum_kept entry c0 hc0 (by omega) (by omega)
  have hl1 : w1.pc = 2601 := hw1pc
  obtain ⟨x, hx, -⟩ : ∃ x, Tau kernel Assumptions.all L g w1 x ∧ True := by
    rcases Relation.ReflTransGen.cases_head hp1 with h | ⟨x, hx, -⟩
    · subst h
      omega
    · exact ⟨x, hx, trivial⟩
  obtain ⟨-, -, hf1, -⟩ := win_cases hx
  let v := if l = 0 then Value.bits 32 (BitVec.ofNat 64 1065353216) else .float .f32 l
  let u1 := next (setReg w1 1762 v)
  have hsel : kernel.code[2601]? = some
      ⟨none, .int ⟨.selp, .float .f32, false, [some 1762],
        [.f32imm 1065353216, .reg 1915, .reg 178]⟩⟩ := code_at% 2601
  have hstep1 : Tau kernel Assumptions.all L g w1 u1 := by
    refine V5.Core.out_tau hf1 (hl1 ▸ hsel) rfl rfl ?_
    rw [Ref.Softmax.execLocalA_plain (Ref.Epilogue.emu_ge (by omega)) rfl]
    have hr : w1.regs 1915 = some (.float .f32 l) := (hreg 1915).trans hsum
    have ht := V5.Step.execLocal_selp_of (L := L) (g := g) (ty := .float .f32) (d := 1762)
      (a := .f32imm 1065353216) (va := .bits 32 (BitVec.ofNat 64 1065353216))
      ((hreg 178).trans h178) rfl (V5.Step.readValue_reg hr) rfl rfl
    simpa only [u1, v, decide_eq_true_eq] using ht
  have u1pc : u1.pc = 2602 := congrArg (· + 1) hl1
  have hv : valFloat .f32 v = .ok (V5.Step.recipV l) := by
    unfold v V5.Step.recipV
    split
    · exact Softmax.Data.floatWordOne
    · exact V5.Core.valFloat_fl _
  let u2 := next (setReg u1 1761 (.float .f32 (1 / V5.Step.recipV l)))
  have hstep2 : Tau kernel Assumptions.all L g u1 u2 := by
    refine V5.Core.out_tau hf1 (u1pc ▸ Ref.Epilogue.code_2602) rfl rfl ?_
    exact V5.Step.exec_rcp_fin (Lib.approx_2602 (L := L) (g := g) u1pc).1
      (by simp [u1, next, setReg]) hv (V5.Step.recipV_ne_zero l)
  have hpath : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w1 u2 :=
    .head hstep1 (.single hstep2)
  have u2pc : u2.pc = 2603 := congrArg (· + 1) u1pc
  have same : t = u2 := by
    rcases V5.Core.rtg_tau_total (hp1.tail hT) hpath with h | h
    · exact tau_same z_fwd (by omega) h (by omega)
    · exact (tau_same z_fwd (by omega) h (by omega)).symm
  rw [same]
  simp [u2, next, setReg, V5.Step.recipV]

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end
