-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Kernels.InklingRelDecode.Proof.Lib.RuleFrame
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
public import Kernels.InklingRelDecode.Proof.Lib.EventReturnFrame

/-! ## Ref.PrologueValsFrame -/

section

public section

/-! # Registers the prologue's code does not write (pure V5)

The data facts of the prologue's value machine are registers that, once written, no local
instruction of the prologue writes again. A data fact therefore survives every local step from its
writer to the prologue's exit (pc 574), whatever the path:

* `regionB lo hi R`: a Boolean check that every local step from a position in `[lo, hi]` stays in
  `[lo, hi]` and writes no register of `R` (`tau_region`, `region_frame`);
* `scanL`, `writersL`: one scan of the prologue's code (its structure and the positions of the local
  writers of each register), from which `regionB` follows for every `lo` (`regionB_of_scan`);
* `eventTmpl_kept_at`, `eventTmpl_return_frame_at`: an event writes only its instruction's
  registers and leaves the thread at its position or the next one.

These are the V5 restatements of `Lemmas/Flow/RegionFrame.lean` and `Lemmas/Flow/RegionTable.lean`,
over the Flow-free register frames of `Lemmas/Register`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.EventFrame PTX.V5 PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-! ## Regions of the code -/

/-- Every local step from a position in `[lo, hi]` stays in `[lo, hi]` and writes no register of
`R`: a local instruction writes none of `R`, continues inside (a jump's target inside, the next
position at most `hi`), a guarded event may be skipped to the next position (at most `hi`), and an
unguarded event performs no local step. -/
@[expose] def regionB (K : Kernel) (lo hi : Nat) (R : List Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    match K.code[lo + i]? with
    | none => true
    | some ins =>
      if ins.op.isLocal then
        R.all (fun r => !(writesRegs ins.op).contains r) && Nat.blt (lo + i) hi &&
          (match ins.op with
            | .bra tgt _ => Nat.ble lo tgt && Nat.ble tgt hi
            | .brx .. => false
            | _ => true)
      else ins.guard.isNone || Nat.blt (lo + i) hi

theorem regionB_at {lo hi : Nat} {R : List Nat} (h : regionB K lo hi R = true) {pc : Nat}
    (h1 : lo ≤ pc) (h2 : pc ≤ hi) {ins : Instr} (hc : K.code[pc]? = some ins) :
    (if ins.op.isLocal then
        R.all (fun r => !(writesRegs ins.op).contains r) && Nat.blt pc hi &&
          (match ins.op with
            | .bra tgt _ => Nat.ble lo tgt && Nat.ble tgt hi
            | .brx .. => false
            | _ => true)
      else ins.guard.isNone || Nat.blt pc hi) = true := by
  have := List.all_eq_true.mp h (pc - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (pc - lo) = pc by omega, hc] at this
  exact this

/-- **One local step inside a region** stays inside and keeps the registers of `R`. -/
theorem tau_region (hA : RulesFrame A) {lo hi : Nat} {R : List Nat}
    (hB : regionB K lo hi R = true) (hS : ∀ pc, lo ≤ pc → pc ≤ hi → SegFreePc A pc)
    {u u1 : TState} (ht : Tau K A L g u u1) (h1 : lo ≤ u.pc) (h2 : u.pc ≤ hi) :
    lo ≤ u1.pc ∧ u1.pc ≤ hi ∧ ∀ r ∈ R, u1.regs r = u.regs r := by
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : K.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      have hb := regionB_at hB h1 h2 hc
      simp only [hc] at ht
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          have hgd : ins.guard.isSome := by
            cases hgi : ins.guard with
            | none => rw [hgi] at hg; simp [guardHolds, pure, Except.pure] at hg
            | some _ => rfl
          refine ⟨by simp [skip]; omega, ?_, fun _ _ => rfl⟩
          simp only [skip]
          split at hb
          · simp only [Bool.and_eq_true, Nat.blt_eq] at hb
            omega
          · simp only [Bool.or_eq_true, Nat.blt_eq, Option.isNone_iff_eq_none] at hb
            rcases hb with hb | hb
            · rw [hb] at hgd; cases hgd
            · omega
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA A L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              have fr := execLocalA_frame hA he (hS u.pc h1 h2)
              simp only [hl, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hb
              obtain ⟨⟨hw, hlt⟩, hj⟩ := hb
              have key : ∀ (op : Op), (match op with
                  | .bra tgt _ => Nat.ble lo tgt && Nat.ble tgt hi
                  | .brx .. => false
                  | _ => true) = true →
                  (t'.pc = nextPc op u.pc ∨ BrxTarget op t'.pc) → lo ≤ t'.pc ∧ t'.pc ≤ hi := by
                intro op hj hp
                cases op <;> simp only [nextPc, BrxTarget, Bool.and_eq_true, Nat.ble_eq,
                  or_false, reduceCtorEq] at hj hp ⊢ <;> omega
              obtain ⟨k1, k2⟩ := key ins.op hj fr.pc
              exact ⟨k1, k2, fun r hr => fr.regs r (by
                have := List.all_eq_true.mp hw r hr; simpa using this)⟩
          · simp [hl] at ht

/-- **Local steps inside a region** keep the registers of `R`. -/
theorem region_frame (hA : RulesFrame A) {lo hi : Nat} {R : List Nat}
    (hB : regionB K lo hi R = true) (hS : ∀ pc, lo ≤ pc → pc ≤ hi → SegFreePc A pc)
    {u t' : TState} (h : Relation.ReflTransGen (Tau K A L g) u t') (h1 : lo ≤ u.pc)
    (h2 : u.pc ≤ hi) : ∀ r ∈ R, t'.regs r = u.regs r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intros; rfl
  | head ht _ ih =>
    obtain ⟨a1, a2, a3⟩ := tau_region hA hB hS ht h1 h2
    intro r hr
    rw [ih a1 a2 r hr, a3 r hr]

/-! ## One scan of the code -/

/-- The structure of one position: a local instruction continues before `hi` (a jump goes forward,
not past `hi`); an unguarded event stops, a guarded one may be skipped before `hi`. -/
@[expose] def instrOk (hi : Nat) (ins : Instr) (pc : Nat) : Bool :=
  if ins.op.isLocal then Nat.blt pc hi && (match ins.op with
      | .bra tgt _ => Nat.blt pc tgt && Nat.ble tgt hi
      | .brx .. => false
      | _ => true)
  else ins.guard.isNone || Nat.blt pc hi

/-- Every instruction of the list, at its position from `n`, passes `P`. -/
@[expose] def scanL (P : Instr → Nat → Bool) : List Instr → Nat → Bool
  | [], _ => true
  | ins :: xs, n => P ins n && scanL P xs (n + 1)

/-- The positions of local instructions that write `r`. -/
@[expose] def writersL (r : Nat) : List Instr → Nat → List Nat
  | [], _ => []
  | ins :: xs, n =>
    (if ins.op.isLocal && (writesRegs ins.op).contains r then [n] else []) ++ writersL r xs (n + 1)

theorem scanL_get {P : Instr → Nat → Bool} :
    ∀ {xs : List Instr} {n i : Nat} {ins : Instr}, scanL P xs n = true → xs[i]? = some ins →
      P ins (n + i) = true
  | [], _, _, _, _, h => by simp at h
  | x :: xs, n, 0, ins, h, hx => by
    obtain rfl : x = ins := by simpa using hx
    simpa [scanL] using (Bool.and_eq_true_iff.mp h).1
  | x :: xs, n, i + 1, ins, h, hx => by
    have := scanL_get (Bool.and_eq_true_iff.mp h).2 (by simpa using hx)
    rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem mem_writersL {r : Nat} :
    ∀ {xs : List Instr} {n i : Nat} {ins : Instr}, xs[i]? = some ins → ins.op.isLocal = true →
      (writesRegs ins.op).contains r = true → n + i ∈ writersL r xs n
  | [], _, _, _, h, _, _ => by simp at h
  | x :: xs, n, 0, ins, hx, hl, hw => by
    obtain rfl : x = ins := by simpa using hx
    have hw' : r ∈ writesRegs x.op := by simpa using hw
    simp [writersL, hl, hw']
  | x :: xs, n, i + 1, ins, hx, hl, hw => by
    have := mem_writersL (n := n + 1) (r := r) (by simpa using hx) hl hw
    rw [show n + 1 + i = n + (i + 1) by omega] at this
    simp [writersL, this]

/-- **A region from one scan**: the code from `lo0` to `hi` passes `instrOk`, and the local writers
of the registers of `R` lie before `lo`. -/
theorem regionB_of_scan {lo0 hi lo : Nat} {R : List Nat} (h0 : lo0 ≤ lo)
    (hs : scanL (instrOk hi) ((K.code.drop lo0).take (hi + 1 - lo0)) lo0 = true)
    (hw : ∀ r ∈ R, ∀ pc ∈ writersL r ((K.code.drop lo0).take (hi + 1 - lo0)) lo0, pc < lo) :
    regionB K lo hi R = true := by
  unfold regionB
  rw [List.all_eq_true]
  intro i hi'
  have hi2 := List.mem_range.mp hi'
  cases hc : K.code[lo + i]? with
  | none => rfl
  | some ins =>
    have hx : ((K.code.drop lo0).take (hi + 1 - lo0))[lo + i - lo0]? = some ins := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show lo0 + (lo + i - lo0) = lo + i by omega]
      exact hc
    have hok := scanL_get hs hx
    rw [show lo0 + (lo + i - lo0) = lo + i by omega] at hok
    simp only [instrOk] at hok
    by_cases hl : ins.op.isLocal = true
    · simp only [hl, ↓reduceIte, Bool.and_eq_true] at hok ⊢
      refine ⟨⟨?_, hok.1⟩, ?_⟩
      · rw [List.all_eq_true]
        intro r hr
        by_contra hn
        have hn' : (writesRegs ins.op).contains r = true := by simpa using hn
        have := mem_writersL (n := lo0) (r := r) hx hl hn'
        have := hw r hr _ (by rwa [show lo0 + (lo + i - lo0) = lo + i by omega] at this)
        omega
      · have hm := hok.2
        revert hm
        cases ins.op <;> simp only [Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, imp_self,
          Bool.false_eq_true]
        omega
    · simp only [Bool.not_eq_true] at hl
      simpa [hl] using hok

/-! ## The prologue's code -/

/-- Every local rule of the kernel's assumptions writes only its instruction's registers. -/
theorem rulesFrame : RulesFrame Assumptions.all := Lib.rulesFrame

/-- No assumption takes a segment in the prologue (pcs 27 to 574). -/
theorem segFree_range {pc : Nat} (h1 : 27 ≤ pc) (h2 : pc ≤ 574) :
    SegFreePc Assumptions.all pc := by
  have h : ∀ q ∈ List.range' 27 548, Assumptions.emuSites.contains q = false := by decide +kernel
  intro a ha L g t ht
  exact Ref.Prologue.segFree_all (ht ▸ h pc (List.mem_range'_1.mpr ⟨by omega, by omega⟩)) a ha

/-- The prologue's code, from its first position to its exit. -/
abbrev slice : List Instr := (kernel.code.drop 27).take (574 + 1 - 27)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end
