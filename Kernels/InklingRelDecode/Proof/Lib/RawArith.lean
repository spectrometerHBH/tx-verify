-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.Segments
public import Lemmas.Flow.Havoc
public import Lemmas.Flow.RegBits
public import Lemmas.Flow.Arith32
public import Lemmas.Flow.Facts
import Lemmas.Isa.Rule

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

variable {L : Launch} {g pc : Nat} {t : TState} {ii : IntInstr}

theorem intRules (a : Assumption) (ha : a ∈ Assumptions.all) :
    a.localRule L g t (.int ii) = none := by
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · exact Assumption.idealReal_localRule_none fun f h => by
      simp [Assumption.FloatForm.ofOp] at h
  · exact Assumption.approxExact_localRule_none fun f h => by
      simp [Assumption.ApproxForm.ofOp] at h
  all_goals first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact]

/-- At a worker instruction the integer evaluator determines both the written word
and any fault caused by a register payload with no integer interpretation. -/
theorem workerInt (hr : ii.rule = some .threadInt) (hp : t.pc = pc)
    (hs : Assumptions.emuSites.contains pc = false) :
    execLocalA Assumptions.all L g t (.int ii) = execInt L g t ii := by
  rw [(segFree hs).exec hp,
    execLocalRule_of_none (fun a ha => intRules a ha), execLocal_int hr]

/-- A one-register integer step. The value theorem need only describe successful
evaluation. A failed evaluation gives the terminal alternative in SegU. -/
theorem scalarStepU {F G : List (Nat × Value)} {r : Nat} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ii⟩)
    (hl : (Op.int ii).isLocal = true) (hr : ii.rule = some .threadInt)
    (hs : Assumptions.emuSites.contains pc = false)
    (hex : ∀ t u, Holds t.regs F → execInt L g t ii = .ok u → u = PTX.next (setReg t r v))
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hf, hF⟩ := ht
  have heval := workerInt (L := L) (g := g) hr hp hs
  cases he : execInt L g t ii with
  | error fault => exact .inr (dead_of_error (hp ▸ hc) hl hf (heval.trans he))
  | ok u =>
    have htau := tau_of_ok (K := kernel) (hp ▸ hc) hl hf (heval.trans he)
    obtain rfl := hex t u hF he
    exact .inl ⟨_, .single htau, congrArg (· + 1) hp, hsub, hacc, hf, hw _ hF⟩

/-- If an integer register read succeeds, its bits are determined by the stored value. -/
theorem readBits_eq_pattern {r : Nat} {v : Value} {y : BitVec 64}
    (hv : t.regs r = some v) (hy : readBits L g t 32 (.reg r) = .ok y) :
    y = truncBits 32 (v.regBits.getD 0) := by
  cases hx : v.regBits with
  | none =>
    obtain ⟨f, hf⟩ := readBits_regBits_none (w := 32) (L := L) (g := g) hv hx
    rw [hy] at hf
    cases hf
  | some x =>
    rw [readBits_regBits hv hx] at hy
    exact (Except.ok.inj hy).symm

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- Project a successful write onto the next live set. -/
theorem writeLive {val : Nat → Value} {rs rs' : List Nat} {dst : Nat}
    (hl : ∀ r ∈ rs', r = dst ∨ r ∈ rs) {R : Nat → Option Value}
    (hR : Holds R (factsFrom rs val)) :
    Holds (Function.update R dst (some (val dst))) (factsFrom rs' val) := by
  apply holds_of_pointwise
  intro r hr
  by_cases h : r = dst
  · subst r
    exact Function.update_self ..
  · rw [Function.update_of_ne h]
    exact holds_mem hR (mem_factsFrom ((hl r hr).resolve_left h))

/-- A left shift of an arbitrary loaded register. A bad payload ends the thread.
The caller need only give the destination's value and its live set. -/
theorem shiftLive {L : Launch} {g pc dst src : Nat} {s : Int} {rs rs' : List Nat}
    (val : Nat → Value)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.shl, .int .b 32, false, [some dst],
      [.reg src, .imm s]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false) (hr : src ∈ rs)
    (hv : val dst = .bits 32 (Arith32.shl ((val src).regBits.getD 0) s))
    (hl : ∀ r ∈ rs', r = dst ∨ r ∈ rs) :
    SegU kernel Assumptions.all L g pc (factsFrom rs val) (pc + 1) (factsFrom rs' val) := by
  apply scalarStepU hc rfl rfl hs (r := dst) (v := val dst)
  · intro t u hR he
    have himm : readBits L g t 32 (.imm s) = .ok (Arith32.i32 s) := rfl
    simp only [execInt, DType.width, himm, bind, Except.bind, pure, Except.pure] at he
    cases hx : readBits L g t 32 (.reg src) <;> rw [hx] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hR (mem_factsFrom hr)) hx] at he
    rw [hv]
    exact (Except.ok.inj he).symm
  · exact fun _ hR => writeLive hl hR

/-- The 32 low bits, when an integer operand can be read. -/
noncomputable abbrev word (v : Value) := truncBits 32 (v.regBits.getD 0)

theorem madStep {L : Launch} {g pc : Nat} {dst a b c : Nat} {F G : List (Nat × Value)}
    {va vb vc : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.mad .lo, .int .s 32, false, [some dst],
      [.reg a, .reg b, .reg c]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false)
    (ha : (a, va) ∈ F) (hb : (b, vb) ∈ F) (hcv : (c, vc) ∈ F)
    (hwrite : ∀ R, Holds R F → Holds (Function.update R dst (some (.bits 32
      (truncBits 32 (word va * word vb + word vc))))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  apply scalarStepU hc rfl rfl hs
  · intro t u hF he
    simp only [execInt, DType.width, bind, Except.bind, pure, Except.pure] at he
    cases h1 : readBits L g t 32 (.reg a) <;> rw [h1] at he <;> try contradiction
    cases h2 : readBits L g t 32 (.reg b) <;> rw [h2] at he <;> try contradiction
    cases h3 : readBits L g t 32 (.reg c) <;> rw [h3] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hF ha) h1,
      readBits_eq_pattern (holds_mem hF hb) h2,
      readBits_eq_pattern (holds_mem hF hcv) h3] at he
    exact (Except.ok.inj he).symm
  · exact hwrite

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
