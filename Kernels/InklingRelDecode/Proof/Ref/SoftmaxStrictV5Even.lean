-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Arith
import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Lib.PlainExec
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Tab

/-! ## Ref.SoftmaxStrictV5Even -/

section

public section

/-! # The even 64-bit words of the softmax (pure V5)

`EvenReg t r`: register `r` holds an even 64-bit word. An instruction of the softmax's domain for
which `evenOut` names a destination writes an even word there when the sources `evenOut` reads
are even (`evenOut_sound`): the 64-bit `add` of two even words or of an even word and an even
immediate, the `mad.wide` of 32-bit operands by an even immediate onto an even word, and the
64-bit `shl` by a positive immediate. The arithmetic is modulo `2 ^ 64`, which keeps the parity.

The shift amount of a `shl` is read modulo `2 ^ 32`; the domain's shifts are by less than 64
(`evenFrom`, checked by `decide +kernel`), and no integer instruction is at a software `exp2`
site, so Core's rule runs them (`execLocalA_plain`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

/-- A register holds an even 64-bit word. -/
@[expose] def EvenReg (t : TState) (r : Nat) : Prop :=
  ∃ x : BitVec 64, t.regs r = some (.bits 64 x) ∧ x.toNat % 2 = 0

/-! ## The domain's integer instructions -/

/-- An integer instruction at no software `exp2` site, a `shl` by an immediate only below 64. -/
@[expose] def evenSafe (pc : Nat) (ins : Instr) : Bool :=
  match ins.op with
  | .int i => !Assumptions.emuSites.contains pc && match i.op, i.srcs with
    | .shl, [_, .imm k] => decide (k < 64)
    | _, _ => true
  | _ => true

/-- The check of the code from position `pc` on. -/
@[expose] def evenFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || evenSafe pc ins) && (Nat.blt 2565 pc || evenFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem even_from : evenFrom 574 (kernel.code.drop 574) = true := by decide +kernel

theorem evenFrom_get {pc i : Nat} {l : List Instr} {ins : Instr} (h : evenFrom pc l = true)
    (hi : l[i]? = some ins) (hd : inDom (pc + i) = true) : evenSafe (pc + i) ins = true := by
  have hle : pc + i ≤ 2565 := by
    simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
    omega
  induction l generalizing pc i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [evenFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [Nat.add_zero] at hd ⊢
      rcases h.1 with h1 | h1
      · rw [hd] at h1; cases h1
      · exact h1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have h2 := h.2.resolve_left (by omega)
      have := ih h2 hi (by rwa [Nat.add_right_comm, Nat.add_assoc]) (by omega)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

theorem evenSafe_at {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : evenSafe pc ins = true := by
  have h574 : 574 ≤ pc := by
    simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
    omega
  have hi : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' h574]; exact hc
  have e : 574 + (pc - 574) = pc := by omega
  have hd' : inDom (574 + (pc - 574)) = true := by rw [e]; exact hd
  have := evenFrom_get even_from hi hd'
  rw [e] at this
  exact this

/-! ## Parity -/

theorem trunc_par {w : Nat} (hw : 0 < w) (z : BitVec 64) :
    (truncBits w z).toNat % 2 = z.toNat % 2 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : w ≠ 0))]

theorem ofInt_par {k : Int} (hk : k % 2 = 0) : (BitVec.ofInt 64 k).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofInt]
  omega

theorem intOf32_par (k : IType) (x : BitVec 64) : intOf k 32 x % 2 = (x.toNat % 2 : Nat) := by
  simp only [intOf, toSigned]
  split_ifs <;> omega

theorem intOf64_par (k : IType) (x : BitVec 64) : intOf k 64 x % 2 = (x.toNat % 2 : Nat) := by
  simp only [intOf, toSigned]
  split_ifs <;> omega

theorem intBits64_par {z : Int} (hz : z % 2 = 0) : (intBits 64 z).toNat % 2 = 0 := by
  rw [intBits, trunc_par (by omega)]; exact ofInt_par hz

variable {L : Launch} {g : Nat}

theorem execLocal_int {t u : TState} {i : IntInstr} (hs : ∀ r, i.rule = some r → r = .threadInt)
    (h : execLocal L g t (.int i) = .ok u) : execInt L g t i = .ok u := by
  cases hr : i.rule with
  | none => simp [execLocal, Op.rule, hr] at h
  | some r =>
    obtain rfl := hs r hr
    simpa [execLocal, Op.rule, hr] using h

theorem readBits_reg {t : TState} {r w : Nat} {x : BitVec 64}
    (h : t.regs r = some (.bits 64 x)) : readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

theorem evenReg_next {t : TState} {d : Nat} {x : BitVec 64} (hx : x.toNat % 2 = 0) :
    EvenReg (PTX.next (setReg t d (.bits 64 x))) d :=
  ⟨x, by simp [PTX.next, setReg], hx⟩

theorem add_even {t u : TState} {k : IType} {d a : Nat} {b : Opnd} {x y z : BitVec 64}
    (ha : t.regs a = some (.bits 64 x)) (hx : x.toNat % 2 = 0)
    (hv : readValue L g t 64 b = .ok (.bits 64 y)) (hb : readBits L g t 64 b = .ok z)
    (hz : z.toNat % 2 = 0)
    (h : execLocal L g t (.int ⟨.add, .int k 64, false, [some d], [.reg a, b]⟩) = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  have ea : readValue L g t 64 (.reg a) = .ok (.bits 64 x) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  simp only [execInt, DType.width, ea, hv, readBits_reg ha, hb, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq] at h
  subst h
  refine evenReg_next ?_
  have h1 := trunc_par (w := 64) (by omega) x
  rw [trunc_par (by omega), BitVec.toNat_add]
  omega

theorem readBits_imm {t : TState} {w : Nat} {v : Int} :
    readBits L g t w (.imm v) = .ok (truncBits w (BitVec.ofInt 64 v)) := rfl

theorem mad_even {t u : TState} {k : IType} {d c : Nat} {a0 : Opnd} {kk : Int} {z : BitVec 64}
    (hc : t.regs c = some (.bits 64 z)) (hz : z.toNat % 2 = 0) (hk : kk % 2 = 0)
    (h : execLocal L g t (.int ⟨.mad .wide, .int k 32, false, [some d], [a0, .imm kk, .reg c]⟩)
      = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  cases ha : readBits L g t 32 a0 with
  | error e =>
    simp [execInt, intResult, DType.width, DType.intLanes?, ha, bind, Except.bind] at h
  | ok x =>
  simp only [execInt, intResult, DType.width, DType.intLanes?, ha, readBits_reg hc, readBits_imm,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  simp only [Nat.reduceMul] at h
  subst h
  refine evenReg_next (intBits64_par ?_)
  have hB : (2 : Int) ∣ intOf k 32 (truncBits 32 (BitVec.ofInt 64 kk)) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 := trunc_par (w := 32) (by omega) (BitVec.ofInt 64 kk)
    have h2 := ofInt_par hk
    rw [intOf32_par]
    omega
  have hC : (2 : Int) ∣ intOf k 64 (truncBits 64 z) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 := trunc_par (w := 64) (by omega) z
    rw [intOf64_par]
    omega
  exact Int.emod_eq_zero_of_dvd (dvd_add (Dvd.dvd.mul_left hB _) hC)

theorem shl_even {t u : TState} {k : IType} {d : Nat} {a0 : Opnd} {kk : Int}
    (hk0 : 0 < kk) (hk : kk < 64)
    (h : execLocal L g t (.int ⟨.shl, .int k 64, false, [some d], [a0, .imm kk]⟩) = .ok u) :
    EvenReg u d := by
  have h := execLocal_int (by
    intro r hr
    unfold IntInstr.rule at hr
    dsimp only at hr
    split at hr <;> simp_all) h
  cases ha : readBits L g t 64 a0 with
  | error e => simp [execInt, DType.width, ha, bind, Except.bind] at h
  | ok x =>
  simp only [execInt, DType.width, ha, readBits_imm, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine evenReg_next ?_
  have hs : (truncBits 32 (BitVec.ofInt 64 kk)).toNat = kk.toNat := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hlt : ¬(truncBits 32 (BitVec.ofInt 64 kk)).toNat ≥ 64 := by omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨m, hm⟩ : ∃ m, kk.toNat = m + 1 := ⟨kk.toNat - 1, by omega⟩
  rw [trunc_par (w := 64) (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs, hm,
    pow_succ, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 64), ← Nat.mul_assoc,
    Nat.mul_mod_left]

/-! ## The theorem -/

theorem evenOut_sound {L : Launch} {g pc : Nat} {t u : TState} {ev : List Nat} {op : Op} {d : Nat}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hpc : t.pc = pc) (hd : inDom pc = true)
    (hev : ∀ r ∈ ev, EvenReg t r)
    (hex : execLocalA Assumptions.all L g t op = .ok u) (ho : evenOut ev op = some d) :
    EvenReg u d := by
  have hs := evenSafe_at hc hd
  cases op with
  | int i =>
    simp only [evenSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    rw [Ref.Prologue.execLocalA_plain (hpc ▸ hs.1) rfl] at hex
    unfold evenOut at ho
    split at ho
    · rename_i a b heq
      injection heq with heq
      subst heq
      cases b with
      | reg b =>
        dsimp only at ho
        split at ho
        · rename_i hcond
          cases ho
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
          obtain ⟨x, hx, hxe⟩ := hev a hcond.1
          obtain ⟨y, hy, hye⟩ := hev b hcond.2
          exact add_even (y := y) hx hxe (by simp [readValue, readReg, hy, pure, Except.pure])
            (readBits_reg hy) (by rw [trunc_par (by omega)]; exact hye) hex
        · cases ho
      | imm kk =>
        dsimp only at ho
        split at ho
        · rename_i hcond
          cases ho
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
          obtain ⟨x, hx, hxe⟩ := hev a hcond.1
          refine add_even hx hxe rfl readBits_imm ?_ hex
          rw [trunc_par (by omega)]
          exact ofInt_par hcond.2
        · cases ho
      | _ => simp at ho
    · rename_i kk c heq
      injection heq with heq
      subst heq
      split at ho
      · rename_i hcond
        cases ho
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        obtain ⟨z, hz, hze⟩ := hev c hcond.2
        exact mad_even hz hze hcond.1 hex
      · cases ho
    · rename_i kk heq
      injection heq with heq
      subst heq
      split at ho
      · rename_i hk0
        cases ho
        have hk : kk < 64 := by simpa using hs.2
        exact shl_even hk0 hk hex
      · cases ho
    · cases ho
  | _ => simp [evenOut] at ho

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
