-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.DataMachineDefs
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
public import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5Exec

/-! ## Common.DataMachine5 -/

section

public section

/-! # The data role as native V5 machines (`Common/DataMachine5.lean`)

The data warps run the prologue (`Ref.Prologue.machine`), hand over at pc 574 to the softmax
(`Ref.Softmax.machine`, parameterised by the hand-off register file `R0`) and at pc 2565 to the
epilogue (`Ref.Epilogue.machine`). This module glues the three native machines with
`SiteMachine.branch`:

* `softEx e L g`: the softmax machine with its register file hidden: a concrete state is one of
  `Ref.Softmax.machine e L g R0` for some `R0` meeting `SoftIn` (the softmax entry contract and
  the hand-off registers the epilogue reads and the softmax never writes);
* `softCode5 e L g`: `softEx` followed by the epilogue of `epiEntry5 e (g % L.block)`;
* `dataCode5 Q L g w`: the prologue followed by `softCode5 (dataEntry5 Q L g w d)`.

The hand-offs `data_handoff5` (pc 574) and `soft_handoff5` (pc 2565) are proved here;
`data_steps5` takes the step obligations of the native prologue and softmax as hypotheses.
`data_enter5` is the startup's `.dp` exit to the first prologue state.

`dataEntry5`, `epiEntry5`, `dataExit5`, `epiExit5` transcribe `dataEntry`, `epiEntry`,
`dataExit`, `epiExit` of `Common/Data.lean` in the Flow-free vocabulary of `Ref/Prologue.lean`
and `Ref/Epilogue.lean`; they are the legacy definitions by `rfl` (`epiEntry5_eq_legacy`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-! ## The hand-off records -/

section Records
open Ref.Prologue

/-- The softmax entry at pc 574 (`dataEntry` of `Common/Data.lean`): the register values the
prologue computes, read as natural numbers. -/
@[expose] def dataEntry5 (Q : Params) (L : Launch) (g : Nat) (w : Value)
    (d : Prologue.Control.D) : Softmax.Control.Entry :=
  {base := w
   split := ctaX L g
   qlen := (word (lenV d)).toNat
   prior := priorV d
   nbias := (shru (positive (addi (word (priorV d)) (-1023))) 7).toNat
   biasOffset := (andi (biased d) (-128)).toNat
   blocks := (numW Q L g d).toNat
   limit := (positive (numW Q L g d)).toNat
   head := ctaY L g * 6
   firstWord := d.first
   stride := Q.strideRel
   splits := Q.splits
   tokens := Q.nTok
   rel := Q.relBase
   outBase := Q.oBase
   lseBase := Q.lseBase}

/-- The prologue hands over at its last site. -/
@[expose] def dataExit5 (Q : Params) (L : Launch) (g : Nat) (w : Value)
    (d : Prologue.Control.D) : Option Softmax.Control.Entry :=
  if d.site = .exit then some (dataEntry5 Q L g w d) else none

end Records

open Classical in
/-- The address numbers of the epilogue (`epiAddr`): those of the softmax entry when the first
token reads as bits and the row index fits, zeros otherwise. -/
@[expose] def epiAddr5 (e : Softmax.Control.Entry) : Epilogue.Control.Addr :=
  if h : (Epilogue.Control.bitsOf e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31 then
    ⟨e.split, e.head, e.tokens, e.firstWord, e.outBase, e.lseBase, h⟩
  else ⟨0, 0, 0, b32 0, 0, 0, ⟨rfl, by decide⟩⟩

/-- The epilogue entry of thread `t` (`epiEntry`). -/
@[expose] def epiEntry5 (e : Softmax.Control.Entry) (t : Nat) : Epilogue.Control.Entry :=
  ⟨e.base, decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks), Softmax.Control.validRow e t, epiAddr5 e⟩

/-- The softmax hands over at its first epilogue poll. -/
@[expose] def epiExit5 (d : Softmax.Control.D) : Option Unit :=
  if d.site = .epilogue then some () else none

theorem epiEntry5_eq {e : Softmax.Control.Entry}
    (h : (Epilogue.Control.bitsOf e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31)
    (t : Nat) :
    epiEntry5 e t = ⟨e.base, decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks),
      Softmax.Control.validRow e t, ⟨e.split, e.head, e.tokens, e.firstWord, e.outBase,
        e.lseBase, h⟩⟩ := by
  simp only [epiEntry5, epiAddr5, h.1, h.2, and_self, ↓reduceDIte]

/-! ## The softmax with its hand-off register file hidden -/

open Ref.Epilogue (rLow rBase rWarp rTmBase rTokens rFirst rLseBase rOut rFinal oFinal) in
/-- The hand-off registers the epilogue reads at pc 2565 that the softmax code never writes. -/
structure EpiIn (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (R0 : Nat → Option Value) : Prop where
  low : R0 rLow = some (.pred (decide (g % L.block < 32)))
  base : R0 rBase = some e.base
  warp : R0 rWarp = some (b32 (g % L.block / 32))
  tmBase : R0 rTmBase = some (Ref.Epilogue.addBase e.base 256)
  tokens : R0 rTokens = some (b32 e.tokens)
  first : R0 rFirst = some e.firstWord
  lse : R0 rLseBase = some (b64 e.lseBase)
  out : R0 rOut = some (b64 e.outBase)
  final : R0 rFinal = some (b32 ((L.sharedBase + oFinal) % 2^32))
  /-- The address of `o_done`, polled by the softmax. -/
  oDone : R0 623 = some (b32 ((L.sharedBase + 213312) % 2^32))

/-- **The softmax hand-off contract**: the softmax entry registers and those of `EpiIn`. -/
@[expose] def SoftIn (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (R0 : Nat → Option Value) : Prop :=
  Ref.Softmax.EntryRegs e L g R0 ∧ EpiIn e L g R0

/-- **The softmax machine with the hand-off register file hidden**: the states, pcs, guards,
invariant and transition of `Ref.Softmax.machine e L g R0`, which do not depend on `R0`. -/
@[expose, reducible] def softEx (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Ref.Softmax.D
  init := {}
  pc d := Ref.Softmax.Site.pc d.site
  AtD d t := ∃ R0, SoftIn e L g R0 ∧ Ref.Softmax.AtD e L g R0 d t
  atD_pc h := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.atD_pc h
  atD_fault h := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.atD_fault h
  guardOk := Ref.Softmax.guardOk
  guardOk_sound h hg := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.guardOk_sound h hg
  inv := Softmax.Control.Inv e (g % L.block)
  next := Softmax.Control.next e L g

/-- The softmax followed by its epilogue. -/
@[expose, reducible] def softCode5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (softEx e L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g) epiExit5

/-- **The data role**: the prologue, the softmax and the epilogue. -/
@[expose, reducible] def dataCode5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
    (dataExit5 Q L g w)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Steps of the hidden softmax -/

/-- A register file meeting the softmax entry contract of any entry. -/
private def witness (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    Nat → Option Value := fun r =>
  if r = 462 then some (b32 (g % L.block)) else
  if r = 481 then some (b32 e.qlen) else
  if r = 478 then some (b32 e.split) else
  if r = 483 then some (b32 e.nbias) else
  if r = 486 then some (b32 e.blocks) else
  if r = 487 then some (b32 e.limit) else
  if r = 532 then some (b32 e.splits) else
  if r = 490 then some (b32 e.head) else
  if r = 177 then some (.pred (decide (g % L.block % 128 = 0))) else
  if r = 666 then some (Ref.Softmax.u32 L.sharedBase) else
  if r = 463 then some e.base else
  if r = 491 then some (b32 256) else none

private theorem witness_entry (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    Ref.Softmax.EntryRegs e L g (witness e L g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, fun _ => rfl⟩
  · rw [show Ref.Softmax.rTid = 462 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rQlen = 481 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rSplit = 478 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rNbias = 483 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rBlocks = 486 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rLimitW = 487 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rSplits = 532 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rHead = 490 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rLead = 177 by kernel_rfl]; rfl

/-- **Steps of the hidden softmax** from those of the softmax for every entry register file. -/
theorem softEx_stepAt {e : Softmax.Control.Entry} {d : Ref.Softmax.D}
    (hS : ∀ R0, Ref.Softmax.EntryRegs e L g R0 → (Ref.Softmax.machine e L g R0).StepAt d) :
    (softEx e L g).StepAt d := by
  refine ⟨fun hi => (hS _ (witness_entry e L g)).site hi, ?_⟩
  rintro t ev u ins ⟨R0, hin, ha⟩ hi hc hf
  rcases (hS R0 hin.1).step ins ha hi hc hf with (hn | ⟨d', t', hn, hr, hg⟩) | ⟨hn, hd⟩
  · exact .inl (.inl hn)
  · refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
    rcases hg with ⟨ha', hi'⟩ | hUb
    · exact .inl ⟨⟨R0, hin, ha'⟩, hi'⟩
    · exact .inr hUb
  · exact .inr ⟨hn, hd⟩

/-! ## The epilogue hand-off (pc 2565) -/

private theorem noSoftWrites :
    ∀ r ∈ [3, 462, 463, 464, 478, 491, 533, 610, 624, 2023, 2024],
      r ∉ Ref.Softmax.softmaxWrites := by
  intro r hr
  exact Ref.Softmax.not_written_of_scans hr (by decide +kernel) (by decide +kernel)

private theorem token_eq (t : Nat) : Softmax.Control.token t = Epilogue.Control.token t := rfl

private theorem head_eq (h t : Nat) :
    Ref.Softmax.u32 (h + Softmax.Control.headInGroup t) =
      b32 ((h + Epilogue.Control.headInGroup t) % 2^32) := rfl

private theorem bitsOf_eq (v : Value) :
    Softmax.Control.bitsOf v = Epilogue.Control.bitsOf v := by
  cases v <;> rfl

/-- **The softmax-to-epilogue hand-off**: a concrete state of the softmax's exit is one of the
epilogue's first state for `epiEntry5`. -/
theorem soft_handoff5 {e : Softmax.Control.Entry} :
    SiteMachine.Handoff (softEx e L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g) epiExit5 := by
  rintro ⟨s, i, v⟩ _ t hx ⟨R0, ⟨hE, hK⟩, hpc, hsub, hacc, hf, hF, hC, -⟩ hinv
  change (if s = .epilogue then some () else none) = some _ at hx
  split at hx
  · rename_i hs
    subst hs
    obtain ⟨⟨hTok, hHead, hValid, hCol⟩, hSkip, hPar⟩ := hC
    have ok := hinv.entry
    have hgood : (Epilogue.Control.bitsOf e.firstWord).isSome ∧
        e.tokens * e.split + 11 < 2^31 := ⟨bitsOf_eq _ ▸ ok.firstBits, ok.addrRange⟩
    have fr : ∀ r ∈ [3, 462, 463, 464, 478, 491, 533, 610, 624, 2023, 2024],
        t.regs r = R0 r := fun r hr => hF r (noSoftWrites r hr)
    refine ⟨⟨hpc, hsub, hacc, hf, ?_⟩, trivial⟩
    rw [epiEntry5_eq hgood]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Ref.Epilogue.rLow_eq, fr 3 (by simp)]
      have h := hK.low; rwa [Ref.Epilogue.rLow_eq] at h
    · rw [Ref.Epilogue.rBase_eq, fr 463 (by simp)]
      have h := hK.base; rwa [Ref.Epilogue.rBase_eq] at h
    · rw [Ref.Epilogue.rValid_eq]
      rw [show Ref.Softmax.rValid = 175 by kernel_rfl] at hValid
      exact hValid
    · rw [Ref.Epilogue.rTid_eq, fr 462 (by simp)]
      have h := hE.tid; rwa [show Ref.Softmax.rTid = 462 by kernel_rfl] at h
    · rw [Ref.Epilogue.rWarp_eq, fr 464 (by simp)]
      have h := hK.warp; rwa [Ref.Epilogue.rWarp_eq] at h
    · rw [Ref.Epilogue.rTmBase_eq, fr 491 (by simp)]
      have h := hK.tmBase; rwa [Ref.Epilogue.rTmBase_eq] at h
    · rw [Ref.Epilogue.rTokens_eq, fr 533 (by simp)]
      have h := hK.tokens; rwa [Ref.Epilogue.rTokens_eq] at h
    · rw [Ref.Epilogue.rSplit_eq, fr 478 (by simp)]
      have h := hE.split; rwa [show Ref.Softmax.rSplit = 478 by kernel_rfl] at h
    · rw [Ref.Epilogue.rToken_eq]
      rw [show Ref.Softmax.rTok = 496 by kernel_rfl] at hTok
      exact hTok
    · rw [Ref.Epilogue.rHead_eq]
      rw [show Ref.Softmax.rHeadRow = 497 by kernel_rfl] at hHead
      exact hHead
    · rw [Ref.Epilogue.rFirst_eq, fr 610 (by simp)]
      have h := hK.first; rwa [Ref.Epilogue.rFirst_eq] at h
    · rw [Ref.Epilogue.rLseBase_eq, fr 2024 (by simp)]
      have h := hK.lse; rwa [Ref.Epilogue.rLseBase_eq] at h
    · rw [show Ref.Epilogue.rOut = 2023 by kernel_rfl, fr 2023 (by simp)]
      have h := hK.out; rwa [show Ref.Epilogue.rOut = 2023 by kernel_rfl] at h
    · rw [show Ref.Epilogue.rHalf = 1956 by kernel_rfl]
      rw [show Ref.Softmax.rCol = 1956 by kernel_rfl] at hCol
      exact hCol
    · rw [Ref.Epilogue.rSkip_eq]
      rw [show Ref.Softmax.rSkip = 173 by kernel_rfl] at hSkip
      exact hSkip
    · rw [Ref.Epilogue.rFinal_eq, fr 624 (by simp)]
      have h := hK.final; rwa [Ref.Epilogue.rFinal_eq] at h
    · rw [Ref.Epilogue.rZero_eq]
      rw [show Ref.Softmax.rPar0 = 1760 by kernel_rfl] at hPar
      exact hPar
  · cases hx

/-! ## Bounds of the softmax entry (`dataEntry_ok` of `Common/DataBounds.lean`) -/

section Bounds
open Loader.Word32

private theorem add_not_word {n q : Nat} (hq : q < n) (hn : n < 2 ^ 31) :
    add32 (W n) (not32 (W q)) = W (n - 1 - q) := by
  apply BitVec.eq_of_toNat_eq
  have hq' : q < 2 ^ 32 := by omega
  simp only [add32, not32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_not]
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  omega

private theorem word_bound_DataMachine5 (v : BitVec 64) : (truncBits 32 v).toNat < 2^32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem limit_eq_DataMachine5 (b : BitVec 64) (hb : b.toNat < 2^32) :
    (Ref.Prologue.positive b).toNat = if b.toNat < 2^31 then b.toNat else 0 := by
  simp only [Ref.Prologue.positive, Ref.Prologue.scmpi, Ref.Prologue.r32, Ref.Prologue.i32,
    PTX.compare, truncBits, BitVec.toNat_ofNat, toSigned, Int.reducePow]
  generalize b.toNat = z at hb ⊢
  split_ifs <;> simp_all <;> omega

private theorem shift_range (x : BitVec 64) :
    ∃ y : Int, -(2^24) ≤ y ∧ y < 2^24 ∧ Ref.Prologue.div128 x = i32 y := by
  let v := add32 x (shru (shrs x 31) 25)
  let z := toSigned 32 (r32 v)
  have hz : -(2 ^ 31) ≤ z ∧ z < 2 ^ 31 := by
    simp only [z, toSigned, r32, truncBits, BitVec.toNat_ofNat]
    split_ifs <;> omega
  obtain ⟨lo, hi⟩ := hz
  refine ⟨z/128, ?_, ?_, rfl⟩ <;> dsimp only [z] <;> omega

private theorem signed_add (s : Nat) (z : Int) (lo : -(2^31) ≤ s+z) (hi : s+z < 2^31) :
    intOf .s 32 (r32 (add32 (W s) (i32 z))) = s+z := by
  simp only [intOf, ite_true, toSigned, r32, add32, i32, W, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  split <;> omega

private theorem signed_i32 (z : Int) (lo : -(2^31) ≤ z) (hi : z < 2^31) :
    toSigned 32 (r32 (i32 z)) = z := by
  simp only [toSigned, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split <;> omega

private theorem nat_i32 (z : Int) (lo : 0 ≤ z) (hi : z < 2^31) :
    (r32 (i32 z)).toNat = z.toNat := by
  simp only [r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem div_bounds (a : Int) (b : Nat) : min a 0 ≤ a.tdiv b ∧ a.tdiv b ≤ max a 0 ∧
    (a.tdiv b).toNat*b ≤ a.toNat := by
  cases a with
  | ofNat n =>
    have h := Nat.div_le_self n b
    have h' := Nat.div_mul_le_self n b
    change min (n:Int) 0 ≤ (↑(n/b):Int) ∧ (↑(n/b):Int) ≤ max (n:Int) 0 ∧ (n/b)*b≤n
    generalize n/b = k at *
    omega
  | negSucc n =>
    have h := Nat.div_le_self (n+1) b
    change min (Int.negSucc n) 0 ≤ -(↑((n+1)/b):Int) ∧
      -(↑((n+1)/b):Int) ≤ max (Int.negSucc n) 0 ∧ (-(↑((n+1)/b):Int)).toNat*b≤0
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))]
    simp only [Int.negSucc_eq, zero_mul]
    generalize (n+1)/b = k at *
    omega

/-- The next softmax key stays a signed word (`Prologue.Control.key_range`). -/
private theorem key_range5 (hp : Pre Q L m) (s : Nat) (hs : s < Q.splits) (x : BitVec 64) :
    s + ((Ref.Prologue.positive (Ref.Prologue.iters Q.splits s (Ref.Prologue.div128 x))).toNat
      + 1) * Q.splits < 2^31 := by
  obtain ⟨y, lo, hi, hy⟩ := shift_range x
  let p := Q.splits-1-s
  let z : Int := p+y
  let q := z.tdiv (Q.splits : Int)
  have hp₁ := hp.splitsRange
  have pos := hp.splitsPos
  have small : Q.splits < 2^29 := by
    have le : Q.splits ≤ Q.splits*Q.nTok := Nat.le_mul_of_pos_right _ hp.nTokPos
    have slack := hp.outRangeSlack
    unfold heads headDim at slack
    omega
  have hz₁ : -(2^31) ≤ z := by dsimp [z, p]; omega
  have hz₂ : z < 2^31 := by dsimp [z, p]; omega
  have denom : intOf .s 32 (r32 (W Q.splits)) = Q.splits := by
    change toSigned 32 (r32 (W Q.splits)) = _
    rw [r32_W (by omega), toSigned_W (by omega)]
  have eq : Ref.Prologue.iters Q.splits s (Ref.Prologue.div128 x) = i32 q := by
    change intBits 32 ((intOf .s 32 (r32 (add32 (add32 (W Q.splits) (not32 (W s)))
      (Ref.Prologue.div128 x)))).tdiv (intOf .s 32 (r32 (W Q.splits)))) = i32 q
    rw [hy, add_not_word hs (by omega), signed_add _ _ hz₁ hz₂, denom]
    rfl
  rw [eq]
  obtain ⟨lb, ub, quot⟩ := div_bounds z Q.splits
  change min z 0 ≤ q at lb
  change q ≤ max z 0 at ub
  change q.toNat*Q.splits ≤ z.toNat at quot
  have hq₁ : -(2^31) ≤ q := by omega
  have hq₂ : q < 2^31 := by omega
  have test : Ref.Prologue.scmpi .gt .s (i32 q) 0 = decide (0<q) := by
    change decide (toSigned 32 (r32 (i32 q)) > toSigned 32 (i32 0)) = _
    rw [signed_i32 q hq₁ hq₂]
    rfl
  simp only [Ref.Prologue.positive, test, decide_eq_true_eq]
  split
  · rw [nat_i32 q (by omega) hq₂]
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [z, p] at quot
    omega
  · simp; omega

private theorem bitsOf_soft (v : Value) : Softmax.Control.bitsOf v = Ref.Prologue.bitsOf v := by
  cases v <;> rfl

/-- **The softmax entry is in range** (`dataEntry_ok`). -/
theorem dataEntry5_ok (hp : Pre Q L m) (hg : g < L.threads) {d : Prologue.Control.D}
    (hfirst : (Ref.Prologue.bitsOf d.first).isSome) : (dataEntry5 Q L g w d).Ok := by
  have hx := (Lib.coordinate_bounds hp hg).1
  have hb : (Ref.Prologue.numW Q L g d).toNat < 2^32 := word_bound_DataMachine5 _
  refine ⟨hb, limit_eq_DataMachine5 _ hb, bitsOf_soft _ ▸ hfirst, word_bound_DataMachine5 _, ?_, ?_,
    key_range5 hp _ hx _, Lib.split_index_small hp hx⟩
  · change (Ref.Prologue.shru _ 7).toNat < _
    change ((r32 _) >>> 7).toNat < _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := word_bound_DataMachine5
      (Ref.Prologue.positive (Ref.Prologue.addi (Ref.Prologue.word (Ref.Prologue.priorV d))
        (-1023)))
    unfold r32
    omega
  · change (r32 _ &&& i32 (-128)).toNat < _
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (word_bound_DataMachine5 _)

/-- The softmax's first invariant at the hand-off (`soft_initial_inv`). -/
theorem soft_initial_inv5 (hp : Pre Q L m) (hg : g < L.threads) {d : Prologue.Control.D}
    (hfirst : (Ref.Prologue.bitsOf d.first).isSome) :
    Softmax.Control.Inv (dataEntry5 Q L g w d) (g % L.block) {} := by
  refine ⟨dataEntry5_ok hp hg hfirst, ?_, Nat.zero_le _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hp.block]; omega
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h
  · intro _ h; exact (h rfl).elim

end Bounds

/-! ## The softmax hand-off (pc 574) -/

private theorem noProWrites :
    ∀ r ∈ [3, 462, 463, 464, 532], r ∉ Ref.Prologue.prologueWrites := by
  intro r hr
  exact Lib.not_mem_writes (by decide +kernel : Lib.writesOutside kernel Ref.Prologue.writesOf
    [3, 462, 463, 464, 532] 27 548 = true) (by decide +kernel) hr

private theorem trunc_trunc (x : BitVec 64) : truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

private theorem b32_toNat (x : BitVec 64) : b32 x.toNat = .bits 32 x := by
  simp [b32]

private theorem u32_small {n : Nat} (h : n < 2^32) : Ref.Prologue.u32 n = b32 n := by
  rw [Ref.Prologue.u32, Nat.mod_eq_of_lt h]

/-- A query length that survives as an integer reads back as its word. -/
private theorem len_word {a b : Value} (h : ∃ x, Ref.Prologue.subValue a b = .bits 32 x) :
    b32 (Ref.Prologue.word (Ref.Prologue.subValue a b)).toNat = Ref.Prologue.subValue a b := by
  obtain ⟨x, hx⟩ := h
  have bits_word (y : BitVec 64) : b32 (Ref.Prologue.word (.bits 32 (truncBits 32 y))).toNat =
      .bits 32 (truncBits 32 y) := by
    show b32 (truncBits 32 (truncBits 32 y)).toNat = _
    rw [trunc_trunc, b32_toNat]
  cases a with
  | ptr => simp [Ref.Prologue.subValue] at hx
  | _ => exact bits_word _

private theorem addBase_eq (v : Value) (δ : Nat) :
    Ref.Prologue.addBase v δ = Ref.Epilogue.addBase v δ := by
  cases v <;> rfl

/-- **The prologue-to-softmax hand-off**: a concrete state of the prologue's exit is one of the
hidden softmax's first state for `dataEntry5`, with its invariant. -/
theorem data_handoff5 (hp : Pre Q L m) (hg : g < L.threads) :
    SiteMachine.Handoff (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
      (dataExit5 Q L g w) := by
  rintro ⟨site, first, last, seq, el, br⟩ e t hx ⟨R0, hpc, hsub, hacc, hf, hE, hF, hR⟩ ⟨-, hpay⟩
  change (if site = .exit then some _ else none) = some e at hx
  split at hx
  · rename_i hs
    subst hs
    obtain rfl := Option.some.inj hx
    obtain ⟨⟨hX, -, -⟩, hRq, hMb, hPl, hTl⟩ := hR.1
    obtain ⟨hFirst, hLen, -, hNbias, -, -, -, hNum, hLimit, -, hHead, -, -⟩ := hRq
    obtain ⟨-, -, -, hArr⟩ := hPl
    obtain ⟨hTok, hLse, hOut, hBase, -⟩ := hTl
    have fr : ∀ r ∈ [3, 462, 463, 464, 532], t.regs r = R0 r :=
      fun r hr => hF r (noProWrites r hr)
    have coords := Lib.coordinate_bounds hp hg
    have hx' : Ref.Prologue.ctaX L g < 2^32 := by
      show (L.ctaidOf (g / L.block)).get .x < 2^32
      have := coords.1; have := hp.splitsRange; omega
    have hy' : Ref.Prologue.ctaY L g * 6 < 2^32 := by
      show (L.ctaidOf (g / L.block)).get .y * 6 < 2^32
      have := coords.2.1; unfold kvHeads at this; omega
    have hn' : Q.nTok < 2^32 := by have := hp.nTokRange; omega
    have hfirst : (Ref.Prologue.bitsOf first).isSome := hpay.1 (show 41 ≤ 574 by decide)
    have hlen := len_word (hpay.2 (show 130 ≤ 574 by decide))
    have hentry : Ref.Softmax.EntryRegs (dataEntry5 Q L g w ⟨.exit, first, last, seq, el, br⟩)
        L g t.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show Ref.Softmax.rTid = 462 by kernel_rfl, fr 462 (by simp)]
        have h := hE.tid; rwa [show Ref.Startup.regTid = 462 by kernel_rfl] at h
      · rw [show Ref.Softmax.rQlen = 481 by kernel_rfl]
        rw [show Ref.Prologue.regLen = 481 by kernel_rfl] at hLen
        rw [hLen]
        exact congrArg some hlen.symm
      · rw [show Ref.Softmax.rSplit = 478 by kernel_rfl]
        rw [show Ref.Prologue.regX = 478 by kernel_rfl, u32_small hx'] at hX
        exact hX
      · rw [show Ref.Softmax.rNbias = 483 by kernel_rfl]
        rw [show Ref.Prologue.regNbias = 483 by kernel_rfl] at hNbias
        rw [hNbias]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rBlocks = 486 by kernel_rfl]
        rw [show Ref.Prologue.regNum = 486 by kernel_rfl] at hNum
        rw [hNum]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rLimitW = 487 by kernel_rfl]
        rw [show Ref.Prologue.regLimit = 487 by kernel_rfl] at hLimit
        rw [hLimit]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rSplits = 532 by kernel_rfl, fr 532 (by simp)]
        have h := hE.splits; rwa [show Ref.Startup.regSplits = 532 by kernel_rfl] at h
      · rw [show Ref.Softmax.rHead = 490 by kernel_rfl]
        rw [show Ref.Prologue.regHead6 = 490 by kernel_rfl, u32_small hy'] at hHead
        exact hHead
      · rw [show Ref.Softmax.rLead = 177 by kernel_rfl]
        rw [show Ref.Prologue.regArrG = 177 by kernel_rfl] at hArr
        exact hArr
      · have h := hMb.1
        rwa [show Ref.Prologue.regSmem = 666 by kernel_rfl] at h
      · rw [fr 463 (by simp)]
        have h := hE.tmem; rwa [show Ref.Startup.regTmem = 463 by kernel_rfl] at h
      · intro h0
        rw [show Ref.Prologue.regBase256 = 491 by kernel_rfl] at hBase
        rw [hBase]
        rw [show w = b32 0 from h0]
        rfl
    have hepi : EpiIn (dataEntry5 Q L g w ⟨.exit, first, last, seq, el, br⟩) L g t.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Ref.Epilogue.rLow_eq, fr 3 (by simp)]
        have h := hE.p3; rwa [show Ref.Startup.regP3 = 3 by kernel_rfl] at h
      · rw [Ref.Epilogue.rBase_eq, fr 463 (by simp)]
        have h := hE.tmem; rwa [show Ref.Startup.regTmem = 463 by kernel_rfl] at h
      · rw [Ref.Epilogue.rWarp_eq, fr 464 (by simp)]
        have h := hE.warp; rwa [show Ref.Startup.regWarp = 464 by kernel_rfl] at h
      · rw [Ref.Epilogue.rTmBase_eq]
        rw [show Ref.Prologue.regBase256 = 491 by kernel_rfl, addBase_eq] at hBase
        exact hBase
      · rw [Ref.Epilogue.rTokens_eq]
        rw [show Ref.Prologue.regTokens = 533 by kernel_rfl, u32_small hn'] at hTok
        exact hTok
      · rw [Ref.Epilogue.rFirst_eq]
        rw [show Ref.Prologue.regFirst = 610 by kernel_rfl] at hFirst
        exact hFirst
      · rw [Ref.Epilogue.rLseBase_eq]
        rw [show Ref.Prologue.regLse = 2024 by kernel_rfl] at hLse
        exact hLse
      · rw [show Ref.Epilogue.rOut = 2023 by kernel_rfl]
        rw [show Ref.Prologue.regOut = 2023 by kernel_rfl] at hOut
        exact hOut
      · rw [Ref.Epilogue.rFinal_eq]
        have h := hMb.2 11 (by decide)
        rw [show Ref.Prologue.regMbar 11 = 624 by kernel_rfl] at h
        exact h
      · have h := hMb.2 10 (by decide)
        rw [show Ref.Prologue.regMbar 10 = 623 by kernel_rfl] at h
        exact h
    refine ⟨⟨t.regs, ⟨hentry, hepi⟩, hpc, hsub, hacc, hf, fun _ _ => rfl, trivial, nofun⟩,
      soft_initial_inv5 hp hg hfirst, rfl⟩
  · cases hx

/-! ## Steps of the data role -/

/-- **Steps of the data role**, from the steps of the native prologue at its non-exit states and
of the native softmax for every entry register file; the epilogue's are `Ref.Epilogue.stepAt`. -/
theorem data_steps5 (hp : Pre Q L m) (hg : g < L.threads)
    (hPro : ∀ d : Prologue.Control.D, d.site ≠ .exit → (Ref.Prologue.machine Q L g w).StepAt d)
    (hSoft : ∀ e R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.Softmax.machine e L g R0).StepAt d) :
    ∀ d, (dataCode5 Q L g w).StepAt d :=
  SiteMachine.branch_steps
    (fun d hx => hPro d (fun hs => by simp [dataExit5, hs] at hx))
    (fun e => SiteMachine.branch_steps (fun d _ => softEx_stepAt (fun R0 h => hSoft e R0 h d))
      (fun _ d => Ref.Epilogue.stepAt hp d) soft_handoff5)
    (data_handoff5 hp hg)

/-! ## The startup's `.dp` exit -/

/-- **Entry of the data role**: a concrete state of the startup's `.dp` exit is one of the data
role's first state (the prologue's `setmaxnreg` at pc 27), with its invariant. -/
theorem data_enter5 {tm : Nat} {x : BitVec 64} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .dp, tm, x, w⟩ t) :
    (dataCode5 Q L g w).AtD (dataCode5 Q L g w).init t ∧
      (dataCode5 Q L g w).inv (dataCode5 Q L g w).init := by
  obtain ⟨hpc, hsub, hacc, hf, hc, hr⟩ := h
  obtain ⟨c3, c462, cS, cHc, cHr, cPr, cSb, cBt, cKv, cSm⟩ := hc
  obtain ⟨r463, r464, -, rRel, rQs, -, rCu, rSeq, rRl, rQ⟩ := hr
  refine ⟨⟨t.regs, hpc, hsub, hacc, hf, ⟨c3, c462, r463, r464, cS, cHc, cHr, cPr, cSb, cBt, cKv,
    cSm, rRel, rQs, rCu, rSeq, rRl, rQ⟩, fun _ _ => rfl, trivial⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun h => absurd (show 41 ≤ 27 from h) (by decide),
      fun h => absurd (show 130 ≤ 27 from h) (by decide)⟩, rfl⟩

/-! ## The legacy hand-off records -/

theorem epiEntry5_eq_legacy : epiEntry5 = epiEntry := rfl

end
end PTX.Kernels.InklingRelDecode.Proof

end
end
